import Stalemate.Bitboard.Loader.ProbeCheck
import Stalemate.Certificate.Replay.TicketQuick

namespace BitSearch.Correct.Physical
open Chess.Cpp

@[noinline] def checkAll (xs : List Raw) := xs.all checkedRowTables

theorem check_append {xs ys : List Raw} (a : checkAll xs=true) (b : checkAll ys=true) :
    checkAll (xs++ys)=true := by
  unfold checkAll at *
  rw [List.all_append,a,b]
  rfl

theorem each_checked {xs : List Raw} (ok : checkAll xs=true) {x : Raw} (mem : x∈xs) :
    checkedRowTables x=true := List.all_eq_true.mp ok x mem

end BitSearch.Correct.Physical
