import Stalemate.Certificate.Transfer.TicketComplete
import Stalemate.Bitboard.Simulation.ProbeEquivalence

/-! Transfer of an entire checked row tree before solving coverage. -/
namespace Chess.Generator.Scan.Ticket
open Chess.Cpp BitSearch.Correct BitSearch.Fast
variable {a b : List Raw} {n : Nat}

theorem reference_eq (size : n=17 ∨ n=18) (grid : Load.boardPrices BitSearch.geometry=true)
    (tab : Physical.checkAll a=true) : Pass .bitboard n a ↔ Pass .reference n a := by
  simp only [Pass,List.all_eq_true,ok]
  exact forall_congr' fun _ => forall_congr' fun mem =>
    by rw [verify_equivalent size grid (Physical.each_checked tab mem)]

theorem reference_archive (size : n=17 ∨ n=18) (grid : Load.boardPrices BitSearch.geometry=true)
    (tab : Physical.checkAll a=true) (h : Pass .bitboard n a) : Pass .reference n a :=
  (reference_eq size grid tab).mp h

theorem original_certificate
    (grid : Load.boardPrices BitSearch.geometry=true)
    (left : Physical.checkAll a=true) (right : Physical.checkAll b=true)
    (combined : cover a b=true → accelerated=true)
    (coverage : cover a b=true) : certificate=true :=
  (accelerated_equivalent grid (tables left right coverage)).symm.trans (combined coverage)
#print axioms reference_archive
#print axioms original_certificate
end Chess.Generator.Scan.Ticket
