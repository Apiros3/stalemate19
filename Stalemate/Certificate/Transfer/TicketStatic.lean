import Stalemate.Bitboard.Loader.ProbeAll
import Stalemate.Certificate.Replay.TicketLocal
/-! Discharge the generator's static loader checks from the archive,
    with the same containment proof used by the bitboard search. -/
namespace Chess.Generator.Scan.Ticket
open Chess.Cpp BitSearch.Correct
variable {a b : List Raw} {n : Nat}

theorem table_transfer (tests : Physical.checkAll a=true) (all : containsAll n a=true) :
    Scan.checkAll n Physical.checkedRowTables=true := by
  change Scan.checkAll n (index a)=true at all
  rw [checkAll_eq] at all ⊢
  apply List.all_eq_true.mpr
  exact fun _ hx => Physical.each_checked tests (member (List.all_eq_true.mp all _ hx))

theorem tables (odd : Physical.checkAll a=true) (even : Physical.checkAll b=true)
    (coverage : cover a b=true) :
    Joint.checkTogether Physical.checkedRowTables Physical.checkedRowTables=true := by
  rw [cover_eq,Bool.and_eq_true] at coverage
  rw [Joint.joint_eq,table_transfer odd coverage.1,table_transfer even coverage.2]
  rfl

#print axioms tables
end Chess.Generator.Scan.Ticket
