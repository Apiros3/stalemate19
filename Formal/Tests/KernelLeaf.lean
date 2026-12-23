import ScanSplit
namespace Chess.Generator.Scan.Split.Kernel
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
def path := [0,0,0,0,0,3,0,1]
def count :=
  match select 9 path with
  | none => 0
  | some w => (Pawnset.calls w.sh.1 w.todo w.state).length
theorem vectors : count=1 := by decide +kernel
#print axioms vectors
theorem leaf : good 9 path=true := by decide +kernel
#print axioms leaf
end Chess.Generator.Scan.Split.Kernel
