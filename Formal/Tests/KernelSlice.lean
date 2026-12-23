import ScanSplit
namespace Chess.Generator.Scan.Split.KernelSlice
set_option maxHeartbeats 38000000
set_option maxRecDepth 100000
def path := [0,0,0,0,3,9]
def count :=
  match select 9 path with
  | none => 0
  | some w => (Pawnset.calls w.sh.1 w.todo w.state).length
theorem vectors : count=47 := by decide +kernel
#print axioms vectors
theorem slice : good 9 path=true := by decide +kernel
#print axioms slice
end Chess.Generator.Scan.Split.KernelSlice
