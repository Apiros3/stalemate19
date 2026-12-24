import Stalemate.Bitboard.Simulation.ProbeClose
import Stalemate.Bitboard.Attacks.StrikePost
/-! The fast solver and its static loader check suffice. All obligations
    about moves, pruning, board data and cache behavior are discharged. -/
namespace Chess.Generator.Scan
open BitSearch.Correct
set_option maxHeartbeats 900000
set_option maxRecDepth 40000

theorem fast_minimum
    (tables : Joint.checkTogether Physical.checkedRowTables Physical.checkedRowTables=true)
    (ok : accelerated=true) :
    LeastStalemate 19 := by
  apply Physical.complete_of_king _ tables ok
  intro cfg r geo x n v m t path h pre same pay
  exact Physical.Aligned.afterCheck path h geo pre same pay

#print fast_minimum
#print axioms fast_minimum
end Chess.Generator.Scan
