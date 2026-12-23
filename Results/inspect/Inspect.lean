import ArchiveResult
import Forest
import Coverage
open Chess Chess.Generator Chess.Generator.Scan Ticket
namespace Replay
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

theorem archived_results :
    odd.length = 29825 ∧ even.length = 189870 ∧
    Pass .reference 17 odd ∧ Pass .reference 18 even :=
  ⟨oddCount, evenCount, oddReference, evenReference⟩

theorem verified_subtrees :
    part odd even 9 [0,0,0] = true ∧
    part odd even 8 [0,7,6,14,0,17,21] = true :=
  ⟨Forest.anyArchive _ _, Coverage.checked⟩

#check archived_results
#check verified_subtrees
#check minimum_if_covered
#print axioms Chess.upper
#print axioms BitSearch.Fast.Site.actualRule
#print axioms restart_decision
#print axioms verify_equivalent
#print axioms archived_results
#print axioms verified_subtrees
#print axioms minimum_if_covered
end Replay
