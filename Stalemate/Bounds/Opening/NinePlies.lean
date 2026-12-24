import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Opening.Spares
import Stalemate.Bounds.Opening.GuardOpening
import Stalemate.Bounds.Opening.Horizontal
import Stalemate.Bounds.Opening.AnyFile

namespace Chess
open Kind

theorem opposite {p : Pos} {x y : Nat} (hx : x<8) (hy : y<8)
    (lx : ready p.board p.turn x = true) (ly : ready p.board p.turn y = true)
    (lt : x<y) {a b : Sq} (pa : Pin p x a) (pb : Pin p y b)
    (occ : p.board (p.royal p.turn) = some (p.turn,king)) :
    x < (p.royal p.turn).1 ∧ (p.royal p.turn).1 < y := by
  have nx := pin_side hx pa lx occ
  have ny := pin_side hy pb ly occ
  constructor
  · by_cases low : x < (p.royal p.turn).1
    · exact low
    · exact (unique_on_side hx pb pa lx (by unfold mid; arith)).elim
  · by_cases high : (p.royal p.turn).1 < y
    · exact high
    · exact (unique_on_side hy pa pb ly (by unfold mid; arith)).elim

theorem distinct {p : Pos} {x y : Nat} {a b : Sq}
    (pa : Pin p x a) (pb : Pin p y b)
    (opp : x < (p.royal p.turn).1 ∧ (p.royal p.turn).1 < y) : a ≠ b := by
  intro e
  subst b
  have left := pa.2.2.1
  have right := pb.2.2.1
  simp only [between,mid,decide_eq_true_eq] at left right
  rcases left with h|h|h|h <;> rcases right with g|g|g|g <;> omega

private theorem no_left {a k : Sq} {x : Nat}
    (line : between a k (x,1) = true)
    (lt : x<k.1) (notHome : k.2 ≠ 1) (back : k.2=0 → a.2 ≠ 2)
    (rank : a.2=7 ∨ a.2=1 ∨ a.2=2) : 7 ≤ k.1 := by
  simp only [between,mid,decide_eq_true_eq] at line
  rcases line with g|g|g|g <;> arith

theorem loose_tight {q : Pos} (turn : q.turn=white) (mate : stale q = true)
    (l : Loose q) (k : q.board (q.royal q.turn) = some (q.turn,king))
    {x y : Nat} (hx : x<8) (hy : y<8)
    (lx : ready q.board q.turn x = true) (ly : ready q.board q.turn y = true)
    (lt : x<y) : False := by
  obtain ⟨a,pa⟩ := pinned mate hx lx
  obtain ⟨b,pb⟩ := pinned mate hy ly
  have opp := opposite hx hy lx ly lt pa pb k
  have ne := distinct pa pb opp
  have stat : q.royal q.turn = (4,back q.turn) := by rw [turn]; exact l.station
  obtain ⟨u,slides⟩ := l.sliders
  have sole : ∀ v n, n<8 → ready q.board q.turn n = true → Pin q n v → v=u := by
    intro v n hn live pn
    have nf := pin_far mate stat hn live pn
    have off := pin_side hn pn live k
    have line := pn.2.2.1
    rw [stat] at line off
    obtain ⟨d,z,here,ene,slide⟩ := pn.2.1
    have blackpiece : d=black := by rw [turn] at ene; cases d <;> simp_all [white,black]
    subst d
    have rank := slides v pn.1 z here slide
    have inside := ((mem_squares v).mp pn.1).1
    rw [turn] at nf line
    simp only [between,decide_eq_true_eq,mid,white,home,front,back,if_true] at line nf off
    rcases rank with r|r|r|r
    · omega
    · omega
    · omega
    · exact r
  exact ne ((sole a x hx lx pa).trans (sole b y hy ly pb).symm)

theorem guard_tight {q : Pos} (turn : q.turn=white) (mate : stale q = true)
    (g : Guard q) (k : q.board (q.royal q.turn) = some (q.turn,king))
    {x y : Nat} (hx : x<8) (hy : y<8)
    (lx : ready q.board q.turn x = true) (ly : ready q.board q.turn y = true)
    (lt : x<y) : False := by
  by_cases rank : (q.royal q.turn).2 = home q.turn
  · obtain ⟨a,pa,j,atA,kindA⟩ := horizontal_pinned mate rank hx lx
    obtain ⟨b,pb,i,atB,kindB⟩ := horizontal_pinned mate rank hy ly
    have ne := distinct pa pb (opposite hx hy lx ly lt pa pb k)
    obtain ⟨u,uq⟩ := g.queenOnly
    have sole : ∀ v n z, Pin q n v → q.board v = some (!q.turn,z) →
        (z=rook ∨ z=queen) → v=u := by
      intro v n z pn occ o
      have one := (horizontal_line rank pn.2.2.1).1
      rw [turn] at one occ
      rcases o with rfl|rfl
      · rcases g.rooks v pn.1 occ with h|h <;> simp [h,home,white] at one
      · exact uq v pn.1 occ
    exact ne ((sole a x j pa atA kindA).trans (sole b y i pb atB kindB).symm)
  · obtain ⟨a,pa⟩ := pinned mate hx lx
    obtain ⟨b,pb⟩ := pinned mate hy ly
    have opp := opposite hx hy lx ly lt pa pb k
    obtain ⟨d,z,here,ene,slide⟩ := pa.2.1
    have db : d=black := by rw [turn] at ene; cases d <;> simp_all [white,black]
    subst d
    have ra := g.sliders a pa.1 z here slide
    have one : home q.turn=1 := by rw [turn]; rfl
    rw [one] at rank
    have line := pa.2.2.1
    rw [one] at line
    have far : (q.royal q.turn).2=0 → a.2 ≠ 2 := by
      have f : front q.turn=2 := by rw [turn]; rfl
      have r : back q.turn=0 := by rw [turn]; rfl
      rw [←f,←r]
      exact fun st => pin_far_any mate st hx lx pa
    have left := no_left line opp.1 rank far ra
    omega

theorem at_most_one {q : Pos} (turn : q.turn=white) (mate : stale q = true)
    (h : Partial q) (k : q.board (q.royal q.turn) = some (q.turn,king)) :
    (liveFiles q.board q.turn).length ≤ 1 := by
  generalize e : liveFiles q.board q.turn = l
  match l with
  | [] | [_] => simp
  | x::y::rest =>
    have sort := ordered q.board q.turn
    rw [e] at sort
    simp only [List.pairwise_cons,List.forall_mem_cons] at sort
    have hxy : x<y := sort.1.1
    obtain ⟨hx,lx⟩ := live_mem.mp (show x ∈ liveFiles q.board q.turn by rw [e]; simp)
    obtain ⟨hy,ly⟩ := live_mem.mp (show y ∈ liveFiles q.board q.turn by rw [e]; simp)
    rcases h with u|u
    · exact (loose_tight turn mate u k hx hy lx ly hxy).elim
    · exact (guard_tight turn mate u k hx hy lx ly hxy).elim

theorem no_eight {ms : List Move} {q : Pos} (game : play start ms = some q)
    (mate : stale q = true) (eight : ms.length=8) : False := by
  have kingAt := royals_play game
  have last := two_pins mate kingAt
  have turn := final_turn game
  rw [eight] at turn
  change q.turn=white at turn
  rw [turn] at last
  match ms with
  | [] | [_] => simp at eight
  | m::n::ms =>
    simp only [List.length_cons] at eight
    simp only [play] at game
    cases h : move? start m with
    | none => simp [h] at game
    | some p =>
      cases g : move? p n with
      | none => simp [h,g] at game
      | some r =>
        simp [h,g] at game
        have opening : 7 ≤ (liveFiles r.board white).length := opener h g white
        obtain ⟨hs,hk,hb⟩ := opener_extra h g white
        have t : Tight r white := ⟨hs,hk,fun a ha d z occ ne slide => .inl (hb a ha d z occ ne slide)⟩
        have extra := partial_history t (guard_open h g hb) game (by omega)
        have one := at_most_one turn mate extra kingAt
        rw [turn] at one
        have t' := tight_history t game (by omega)
        have endT : Tight q q.turn := by rw [turn]; exact t'
        have zero := tight_no_ready mate endT kingAt
        rw [turn] at zero
        have tail := losses game white
        omega

theorem lower_nine {n : Nat} (h : possibleAt n) : 9 ≤ n := by
  have lo := lower h
  obtain ⟨ms,rfl,st⟩ := h
  cases game : play start ms with
  | none => simp [endsStale,game] at st
  | some q =>
    have ne : ms.length ≠ 8 := fun e => no_eight game (by simpa [endsStale,game] using st) e
    omega

#print axioms lower_nine
end Chess
