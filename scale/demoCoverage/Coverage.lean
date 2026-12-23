import CoverageRange000000
import CoverageRange000004
import CoverageRange000008
import CoverageRange000012
import CoverageRange000016
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
namespace Coverage
theorem combined0_8 : rangeOK (inside Replay.odd Replay.even 9 [0, 0, 0, 0, 3, 9]) 0 8=true :=
  rangeJoin (f:=inside Replay.odd Replay.even 9 [0, 0, 0, 0, 3, 9]) (base:=0) (i:=4) (j:=4) CoverageRange000000.passed CoverageRange000004.passed
theorem combined8_8 : rangeOK (inside Replay.odd Replay.even 9 [0, 0, 0, 0, 3, 9]) 8 8=true :=
  rangeJoin (f:=inside Replay.odd Replay.even 9 [0, 0, 0, 0, 3, 9]) (base:=8) (i:=4) (j:=4) CoverageRange000008.passed CoverageRange000012.passed
theorem combined0_16 : rangeOK (inside Replay.odd Replay.even 9 [0, 0, 0, 0, 3, 9]) 0 16=true :=
  rangeJoin (f:=inside Replay.odd Replay.even 9 [0, 0, 0, 0, 3, 9]) (base:=0) (i:=8) (j:=8) combined0_8 combined8_8
theorem combined0_18 : rangeOK (inside Replay.odd Replay.even 9 [0, 0, 0, 0, 3, 9]) 0 18=true :=
  rangeJoin (f:=inside Replay.odd Replay.even 9 [0, 0, 0, 0, 3, 9]) (base:=0) (i:=16) (j:=2) combined0_16 CoverageRange000016.passed
theorem arity : width 9 [0, 0, 0, 0, 3, 9]=some 18 := by native_decide
theorem checked : part Replay.odd Replay.even 9 [0, 0, 0, 0, 3, 9]=true := combine (n:=18) arity combined0_18
#check checked
#print axioms checked
end Coverage
