import Stalemate.Constructive.Lists
import Stalemate.Bounds.Ledger.Tally

/-!
Every uncovered friendly square consumes one different active identity.
This uses distinct origins from the chess ledger, including promotions.
-/
namespace Chess.Branch
open Ledger Endpoint
noncomputable section

variable {q : Pos} {l : Labels} {roof : Nat} {m : Placement q} {active : List Sq}

theorem free_bound (g : Valid roof q.board l)
    (covers : ∀ s ∈ squares, unseen m s → (l s).origin ∈ active) :
    count (unseen m) ≤ (active.length : Int) := by
  have distinct := squares_once
  unfold count total
  generalize squares = xs at *
  induction xs generalizing active with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨outside,nd⟩ := List.nodup_cons.mp distinct
    simp only [List.map_cons,List.sum_cons]
    by_cases showX : unseen m x
    · have hx := covers x (by simp) showX
      have pos := List.length_pos_of_mem hx
      have tail : ∀ t ∈ xs, unseen m t → (l t).origin ∈ active.erase (l x).origin := by
        intro t ht ht'
        have ne : (l t).origin ≠ (l x).origin := by
          intro same
          obtain ⟨z,here⟩ := ht'.1
          obtain ⟨u,there⟩ := showX.1
          exact outside ((g.distinct _ _ _ _ here there same) ▸ ht)
        exact (List.finite_mem_erase_of_ne ne).mpr (covers t (by simp [ht]) ht')
      have k := ih tail nd
      rw [List.finite_length_erase_of_mem hx] at k
      rw [show flag (unseen m x) = 1 by simp [flag,showX]]
      omega
    · have k := ih (active:=active) (fun t ht => covers t (by simp [ht])) nd
      simp only [flag,if_neg showX,Int.zero_add]
      exact k

#print axioms free_bound
end
end Chess.Branch
