import RepairedArchive
import Repair
import Specific
open Chess Chess.Generator Chess.Generator.Scan
namespace Replay

set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

theorem collision : Ticket.distinctTargets Contrary.row=false :=
  Ticket.collisionExample

theorem verified_row : verify 18 Contrary.row=true := by
  change Ticket.ok .reference 18 Contrary.row=true
  rw [← Ticket.Quick.run_eq]
  native_decide

theorem old_coverage_fails : Ticket.cover odd even=false := Contrary.failure

theorem resolved_seed :
    Contrary.witness.entries.all
      (Rapid.runChecks (Repair.test 17 odd) (Repair.test 18 even) Contrary.witness)=true :=
  by native_decide

theorem minimum_if_fallback_passes (h : Repair.accelerated odd even=true) :
    LeastStalemate 19 := Repair.finish oddReference evenReference h

#check Contrary.gap
#check old_coverage_fails
#check collision
#check verified_row
#check resolved_seed
#check minimum_if_distinct_covered
#check minimum_if_fallback_passes
#print axioms old_coverage_fails
#print axioms collision
#print axioms verified_row
#print axioms resolved_seed
#print axioms minimum_if_fallback_passes
end Replay
