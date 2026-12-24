import Stalemate.Certificate.Transfer.TicketStatic
import Stalemate.Bitboard.Simulation.ProbeMinimum

/-! The only inputs to the archive theorem are five finite tests and
    the containment check. Every simulation fact is discharged here. -/
namespace Chess.Generator.Scan.Ticket
open Chess.Cpp BitSearch.Correct BitSearch.Fast
variable {a b : List Raw}

theorem archive (odd : Pass .bitboard 17 a) (even : Pass .bitboard 18 b)
    (left : Physical.checkAll a=true) (right : Physical.checkAll b=true)
    (grid : Load.boardPrices BitSearch.geometry=true) (coverage : cover a b=true) :
    LeastStalemate 19 :=
  fast_minimum (tables left right coverage) (accelerated_join odd even coverage grid)

theorem finish (left : Physical.checkAll a=true) (right : Physical.checkAll b=true)
    (combined : cover a b=true → accelerated=true)
    (coverage : cover a b=true) : LeastStalemate 19 :=
  fast_minimum (tables left right coverage) (combined coverage)

#print axioms archive
#print axioms finish
#print axioms Chess.upper
end Chess.Generator.Scan.Ticket
