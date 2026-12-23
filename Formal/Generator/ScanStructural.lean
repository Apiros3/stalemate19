import ScanSplit
/-! Alternative formulation of exactly the same Boolean for direct kernel
    reduction. The interrupted and cached passes are replaced by their
    proved structurally recursive counterpart. -/
namespace Chess.Generator.Scan.Structural
open Chess.Cpp

def verifyRow (n : Nat) (row : Raw) : Bool :=
  (Chess.Cpp.alternatives row).all auditOne &&
  !(Indexed.evaluate Propose.pot row n).found

theorem same (n : Nat) : verifyRow n = verify n := by
  funext x
  simp only [verifyRow,verify,Indexed.decision,Indexed.evaluate_eq]

def test (i : Nat) (path : List Nat) :=
  match Split.select i path with
  | some w => Split.run (verifyRow 17) (verifyRow 18) w
  | none => false

theorem test_eq (i : Nat) (path : List Nat) : test i path = Split.good i path := by
  simp only [test,same,Split.good,Split.verified]
  cases Split.select i path <;> rfl

def certificate := Joint.checkTogether (verifyRow 17) (verifyRow 18)

theorem identical : certificate=Scan.certificate := by
  rw [certificate,same,same,Joint.joint_eq]
  rfl

theorem minimum (ok : certificate=true) : LeastStalemate 19 :=
  Scan.minimum (identical.symm.trans ok)

#print axioms identical
#print axioms test_eq
#print axioms minimum
end Chess.Generator.Scan.Structural
