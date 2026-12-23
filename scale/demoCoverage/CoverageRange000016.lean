import Replay
import TicketLocal
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
namespace CoverageRange000016
theorem localTest : rangeOK (inside [] [] 9 [0, 0, 0, 0, 3, 9]) 16 2=true := by native_decide
theorem passed : rangeOK (inside Replay.odd Replay.even 9 [0, 0, 0, 0, 3, 9]) 16 2=true := by
  have checked := localTest
  rw [rangeOK,List.all_eq_true] at checked ⊢
  exact fun j hj => emptyPart (checked j hj) _ _
#print axioms passed
end CoverageRange000016
