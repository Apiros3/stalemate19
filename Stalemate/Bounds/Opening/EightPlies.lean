import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Opening.Tight
import Stalemate.Bounds.Opening.Capture
import Stalemate.Chess.Royals
import Stalemate.Bounds.Opening.Opening

namespace Chess
open Kind

private theorem no_pin_rank {a : Sq} {x : Nat} {c : Side} (ha : a ∈ squares)
    (betweenPawn : between a (4,back c) (x,home c) = true)
    (off : x ≠ 4) : a.2 ≠ back (!c) ∧ a.2 ≠ home c := by
  have file := ((mem_squares a).mp ha).1
  cases c <;> simp [between,mid,home,back] at betweenPawn ⊢ <;> arith

theorem nil_of_no_members {α : Type _} {xs : List α} (h : ∀ a, a ∉ xs) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs => exact (h x List.mem_cons_self).elim

theorem tight_no_ready {q : Pos} (st : stale q = true) (t : Tight q q.turn)
    (k : q.board (q.royal q.turn) = some (q.turn,king)) :
    (liveFiles q.board q.turn).length = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply nil_of_no_members
  intro x mem
  obtain ⟨hx,live⟩ := live_mem.mp mem
  obtain ⟨a,pa⟩ := pinned st hx live
  have off := pin_side hx pa live k
  have betweenPawn := pa.2.2.1
  rw [t.station] at betweenPawn off
  have no := no_pin_rank pa.1 betweenPawn off
  obtain ⟨d,z,occ,enemy,slide⟩ := pa.2.1
  rcases t.sliders a pa.1 d z occ enemy slide with h|h|h
  · exact no.1 h
  · exact no.2 h
  · exact pin_far st t.station hx live pa h

theorem eight_moves {ms : List Move} {q : Pos}
    (game : play start ms = some q) (mate : stale q = true) : 8 ≤ ms.length := by
  have kingAt := royals_play game
  have last := two_pins mate kingAt
  have loss := losses game q.turn
  have init : (liveFiles start.board q.turn).length = 8 := by cases q.turn <;> decide +kernel
  rw [init] at loss
  match ms with
  | [] | [_] => simp at loss; omega
  | m::n::ms =>
    simp only [List.length_cons] at loss ⊢
    simp only [play] at game
    cases h : move? start m with
    | none => simp [h] at game
    | some p =>
      cases g : move? p n with
      | none => simp [h,g] at game
      | some r =>
        simp [h,g] at game
        have opening : 7 ≤ (liveFiles r.board q.turn).length := opener h g q.turn
        obtain ⟨hs,hk,hb⟩ := opener_extra h g q.turn
        have initialT : Tight r q.turn := ⟨hs,hk,
          fun a ha d z occ ne slide => .inl (hb a ha d z occ ne slide)⟩
        have tail := losses game q.turn
        by_cases enough : ms.length ≥ 6
        · omega
        have t := tight_history initialT game (by omega)
        have zero := tight_no_ready mate t kingAt
        omega

theorem lower {n : Nat} (h : possibleAt n) : 8 ≤ n := by
  obtain ⟨ms,rfl,st⟩ := h
  cases game : play start ms with
  | none => simp [endsStale,game] at st
  | some q => exact eight_moves game (by simpa [endsStale,game] using st)

theorem exclude_seven (n : Nat) (short : n ≤ 7) : ¬ possibleAt n :=
  fun h => (by have := lower h; omega)

#print axioms lower
end Chess
