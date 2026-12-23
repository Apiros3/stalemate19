import CoverageRange000000
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
namespace Coverage
theorem arity : width 8 [0, 7, 6, 14, 0, 17, 21]=some 19 := by native_decide
theorem checked : part Replay.odd Replay.even 8 [0, 7, 6, 14, 0, 17, 21]=true := combine (n:=19) arity CoverageRange000000.passed
#check checked
#print axioms checked
end Coverage
