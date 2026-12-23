import ScanWitness
import ScanCertificate
/-! Optional native examples, outside the dependency tree of ScanCertificate.
    The Boolean reduction in this file trusts Lean's evaluator. -/
namespace Chess.Generator.Scan.Example
open Chess.Cpp
def controls : List (Nat × Nat × Raw) :=
  [(17,41,#[-1,1,-1,-1,6,-1,13,7,8,-1,10,-1,12,-1,-1,15,0,4,8194,9764864,0,0,0]),
   (17,384,#[22,21,-1,14,13,5,6,7,-1,-1,10,-1,12,-1,23,15,0,0,6295552,2147745792,1,0,0]),
   (18,608,#[21,11,4,5,12,14,6,7,-1,-1,-1,-1,-1,13,23,15,0,0,2099200,2147483648,1,0,0]),
   (18,634,#[-1,12,15,6,13,5,21,7,-1,-1,-1,-1,-1,22,14,-1,0,1,2101248,1073741824,1,1,1])]

def passed := controls.all fun (n,_,row) => Witness.reaches n row && verify n row

theorem controls_ok : passed = true := by native_decide

theorem checked (n i : Nat) (row : Raw) (mem : (n,i,row) ∈ controls) :
    row ∈ generatedRows n ∧
    (∀ x ∈ Chess.Cpp.alternatives row, Victim.RowAudit Propose.pot x) ∧
    (Chess.Cpp.evaluate Propose.pot row n).found = false := by
  have yes := List.all_eq_true.mp controls_ok _ mem
  change (Witness.reaches n row && verify n row)=true at yes
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp b
  refine ⟨Witness.member a,fun x hx => Victim.Exec.checkRow_ok (bid:=Propose.bids)
    (List.all_eq_true.mp c x hx),?_⟩
  rw [← Indexed.decision Propose.pot slot]
  simpa using d

#print axioms checked
end Chess.Generator.Scan.Example
