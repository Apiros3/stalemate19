import Stalemate.Generation.Filters.FilterFiles
import Stalemate.Search.Victims.VictimAudit
import Stalemate.Search.Indexed.IndexedFiles

/-! Joint interface for the concrete archive proof. The two evaluations
    in each batch must be proved true, and the proposed filters must be
    related to the generator. No C++ results are imported. -/
namespace Chess.Verification
open Chess.Cpp

structure Batch (n : Nat) where
  rows : List Raw
  engine : Raw → Post.Filters
  prices : Raw → Potential
  bids : Raw → Bids
  slot : Node → Nat

def Batch.check {n : Nat} (b : Batch n) : Bool :=
  Victim.Exec.checkFiles b.rows b.prices b.bids &&
  Indexed.rejected n b.rows b.prices b.slot

theorem minimum (odd : Batch 17) (even : Batch 18)
    (oddCoverage : Post.Pipeline 17 odd.rows odd.engine)
    (evenCoverage : Post.Pipeline 18 even.rows even.engine)
    (oddOK : odd.check = true) (evenOK : even.check = true) :
    LeastStalemate 19 := by
  obtain ⟨oa,os⟩ := Bool.and_eq_true_iff.mp oddOK
  obtain ⟨ea,es⟩ := Bool.and_eq_true_iff.mp evenOK
  exact Indexed.minimum (oddCoverage.retains (.inl rfl)) (evenCoverage.retains (.inr rfl))
    (Victim.Exec.checkFiles_ok oa) (Victim.Exec.checkFiles_ok ea) os es

#print axioms minimum
end Chess.Verification
