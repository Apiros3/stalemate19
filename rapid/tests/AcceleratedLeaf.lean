import Nonempty
import RapidCoverage
open Chess Chess.Generator Chess.Generator.Scan
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000
namespace Specific
theorem reduced : Rapid.portion [] rows 8 path=true := by native_decide
theorem checkedAgain : Ticket.part [] rows 8 path=true :=
  (Rapid.portion_eq _ _ _ _).symm.trans reduced
#print axioms checkedAgain
end Specific
