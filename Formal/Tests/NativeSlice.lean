import ScanSplit
/-! An independently runnable instance of the numerical premise. -/
namespace Chess.Generator.Scan.Split.Example
def path := [0,0,0,0,0,3]
def count :=
  match select 9 path with
  | none => 0
  | some w => (Pawnset.calls w.sh.1 w.todo w.state).length

theorem vectors : count=80 := by native_decide
theorem check : good 9 path=true := by native_decide
theorem subtree : ∃ w, select 9 path=some w ∧ verified w=true := good_ok check
#print axioms subtree
end Chess.Generator.Scan.Split.Example
