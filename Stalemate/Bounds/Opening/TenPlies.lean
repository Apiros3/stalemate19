import Stalemate.Bounds.Opening.LeftWing
import Stalemate.Chess.Mirror
import Stalemate.Bounds.Opening.FlipOpening
import Stalemate.Bounds.Opening.OtherRanks
import Stalemate.Bounds.Opening.KingHorizontal
import Stalemate.Chess.Padding

namespace Chess
open Kind

theorem on_board {p q : Pos} {ms : List Move} (run : play p ms = some q)
    (bounds : ∀ c, p.royal c ∈ squares) : ∀ c, q.royal c ∈ squares := by
  induction ms generalizing p with
  | nil => simp [play] at run; subst p; exact bounds
  | cons m ms ih =>
    rw [play] at run
    cases step : move? p m with
    | none => simp [step] at run
    | some r =>
      simp [step] at run
      exact ih run (mirror_step step bounds).2

theorem mirror_occupied {p : Pos} (king : p.board (p.royal p.turn) = some (p.turn, Kind.king)) :
    (mirror p).board ((mirror p).royal (mirror p).turn) = some ((mirror p).turn,Kind.king) := by
  simp [mirror,mirrorBoard,king,mirrorMan]

private theorem flip_piece {p : Pos} {x : Nat} {k : Kind} :
    (mirror p).board (x,0) = some (white,k) ↔ p.board (x,7) = some (black,k) := by
  change (p.board (x,7)).map mirrorMan = _ ↔ _
  cases p.board (x,7) with
  | none => simp
  | some c => obtain ⟨d,z⟩ := c; cases d <;> simp [mirrorMan,white,black]

theorem clean_back {p : Pos} (turn : p.turn=black) (cn : Clean (mirror p)) :
    (∀ x, x=0 ∨ x=7 → p.board (x,back p.turn) = some (p.turn,rook)) ∧
    (∀ x, x<8 → p.board (x,back p.turn) = none ∨ p.board (x,back p.turn) = some (p.turn,baseKind x)) := by
  rw [turn]
  constructor
  · intro x hx
    exact flip_piece.mp (cn.1 x hx)
  · intro x hx
    rcases cn.2 x hx with e|e
    · left
      change (p.board (x,7)).map mirrorMan = none at e
      simpa using e
    · exact .inr (flip_piece.mp e)

private theorem prefix_free {p r : Pos} {m n : Move} {ms : List Move}
    (h : move? start m = some p) (g : move? p n = some r)
    (rb : ∀ c, r.royal c ∈ squares)
    (first : ∀ x k, p.board (x,7) ≠ some (white,k))
    (none : ∀ l rest s, ms.map mirrorMove = l++rest →
      play (mirror r) l = some s → BackClean s) :
    ∀ l rest s, m::n::ms = l++rest → play start l = some s →
      ∀ x k, s.board (x,7) ≠ some (white,k) := by
  intro l rest s e run x k occ
  cases l with
  | nil =>
    simp [play] at run; subst s
    simp [start,white,black] at occ
  | cons a l =>
    simp only [List.cons_append,List.cons.injEq] at e
    rw [←e.1,play,h] at run
    cases l with
    | nil =>
      simp [play] at run; subst s; exact first x k occ
    | cons b l =>
      have eq := List.cons.inj e.2
      change play p (b::l) = _ at run
      rw [←eq.1,play,g] at run
      have st : play r l = some s := run
      have ma : ms.map mirrorMove = l.map mirrorMove ++ rest.map mirrorMove := by
        rw [eq.2]; exact List.map_append
      apply none _ _ _ ma (mirror_play st rb) x k
      change (s.board (x,7)).map mirrorMan = some (black,k)
      rw [occ]; rfl

/-- White moved last at length nine. Turn the board around after two
    plies so the prospective stalemated side starts on ranks 1 and 2. -/
theorem no_nine {xs : List Move} {q : Pos} (game : play start xs = some q)
    (mate : stale q = true) (len : xs.length = 9) : False := by
  have turn := final_turn game
  rw [len] at turn
  change q.turn = black at turn
  have startBound : ∀ c, start.royal c ∈ squares := by intro c; cases c <;> decide
  have flipmate := mirror_stale (on_board game startBound) mate
  have flipking := mirror_occupied (royals_play game)
  have flipturn : (mirror q).turn = white := by simp [mirror,turn,white,black]
  match xs with
  | [] | [_] => simp at len
  | m::n::ms =>
    have short : (ms.map mirrorMove).length = 7 := by simp at len; simp [len]
    have run := game
    simp only [play] at run
    cases h : move? start m with
    | none => simp [h] at run
    | some p =>
      cases g : move? p n with
      | none => simp [h,g] at run
      | some r =>
        simp [h,g] at run
        obtain ⟨t,guard,clean,high,live,bc,first⟩ := flip_open h g
        have rb := (mirror_step g (mirror_step h startBound).2).2
        have hist := mirror_play run rb
        by_cases side : ((mirror q).royal white).2 = 1
        · have c := king_horizontal t guard clean high hist short live flipturn flipmate flipking side
          obtain ⟨rooks,homeRow⟩ := clean_back turn c
          have both := Wings.both_of_home game mate rooks homeRow
          have away : q.royal q.turn ≠ (4,back q.turn) := by
            rw [turn]; intro st
            change flipRank (q.royal black).2 = 1 at side
            rw [st] at side
            contradiction
          have b := (Wings.wings_bound game mate both).2 away
          omega
        · obtain ⟨c,free⟩ := nonhorizontal t clean bc hist short live flipturn flipmate flipking side
          obtain ⟨rooks,homeRow⟩ := clean_back turn c
          have free' := prefix_free h g rb first free
          have b := Wings.wings_ten game mate rooks homeRow (by rw [turn]; exact free')
          omega

theorem lower_ten {n : Nat} (h : possibleAt n) : 10 ≤ n := by
  have low := lower_nine h
  obtain ⟨ms,rfl,st⟩ := h
  cases game : play start ms with
  | none => simp [endsStale,game] at st
  | some q =>
    have ne : ms.length ≠ 9 := fun e => no_nine game (by simpa [endsStale,game] using st) e
    omega

theorem verified_bounds : possibleAt 19 ∧ ∀ n, possibleAt n → 10 ≤ n :=
  ⟨upper, fun _ => lower_ten⟩

#check verified_bounds
#check four_lengths
#print axioms no_nine
#print axioms verified_bounds
end Chess
