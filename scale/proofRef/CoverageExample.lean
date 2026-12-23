import Replay
set_option maxRecDepth 12000
set_option maxHeartbeats 900000
open Chess Chess.Generator Chess.Generator.Scan Ticket
namespace Replay
def trail := [0,0,0,0,3,9]
theorem size : width 9 trail=some 18 := by native_decide
theorem leftSide : rangeOK (inside odd even 9 trail) 0 8=true := by native_decide
theorem rightSide : rangeOK (inside odd even 9 trail) (0+8) 10=true := by native_decide
theorem example_coverage : part odd even 9 trail=true :=
  combine (n:=18) size (rangeJoin (base:=0) (i:=8) (j:=10) leftSide rightSide)
#print axioms example_coverage
end Replay
