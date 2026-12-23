import DistinctCoverage
import ArchiveResult
namespace Replay
open Chess Chess.Generator Chess.Generator.Scan Ticket
theorem minimum_if_distinct_covered (complete : distinctCover odd even=true) :
    LeastStalemate 19 :=
  minimum_if_distinct oddReference evenReference complete
#check minimum_if_distinct_covered
#print axioms minimum_if_distinct_covered
end Replay
