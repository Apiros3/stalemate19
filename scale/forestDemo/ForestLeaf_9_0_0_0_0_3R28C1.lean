import RapidCoverage
import TicketLocal
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000
namespace ForestLeaf_9_0_0_0_0_3R28C1
theorem checked : rangeOK (inside [] [] 9 [0, 0, 0, 0, 3]) 28 1=true := by
  rw [←Rapid.range_eq]
  native_decide
#print axioms checked
end ForestLeaf_9_0_0_0_0_3R28C1
