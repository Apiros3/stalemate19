import RapidCoverage
import Replay
import TicketLocal
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
namespace CoverageRange000000
theorem passed : rangeOK (inside Replay.odd Replay.even 8 [0, 7, 6, 14, 0, 17, 21]) 0 19=true := by
  rw [←Rapid.range_eq]
  native_decide
#print axioms passed
end CoverageRange000000
