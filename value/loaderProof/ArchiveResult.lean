import ReplayTables
import TicketTransfer
open Chess Chess.Generator Chess.Generator.Scan Ticket
set_option maxRecDepth 50000
set_option maxHeartbeats 2500000
namespace Replay
theorem oddCount : odd.length=29825 := Branch17B00028.count
theorem oddReference : Pass .reference 17 odd :=
  reference_archive (.inl rfl) grid oddTables Branch17B00028.valid
theorem oddRestart : ∀ x ∈ odd, ∀ hash : Chess.Cpp.Node → Nat,
    (BitSearch.Fast.fastRestart load x 17).found =
    (Chess.Cpp.Indexed.restart Propose.pot hash 15 1500000 x 17).found :=
  fun _ mem => restart_decision (.inl rfl) grid
    (BitSearch.Correct.Physical.each_checked oddTables mem)
#check oddCount
#check oddReference
#print axioms oddReference
#print axioms oddRestart
theorem evenCount : even.length=189870 := Branch18B00184.count
theorem evenReference : Pass .reference 18 even :=
  reference_archive (.inr rfl) grid evenTables Branch18B00184.valid
theorem evenRestart : ∀ x ∈ even, ∀ hash : Chess.Cpp.Node → Nat,
    (BitSearch.Fast.fastRestart load x 18).found =
    (Chess.Cpp.Indexed.restart Propose.pot hash 15 1500000 x 18).found :=
  fun _ mem => restart_decision (.inr rfl) grid
    (BitSearch.Correct.Physical.each_checked evenTables mem)
#check evenCount
#check evenReference
#print axioms evenReference
#print axioms evenRestart
theorem referenceCertificate (complete : cover odd even=true) : certificate=true :=
  original_certificate grid oddTables evenTables combined complete
theorem minimum_if_covered (complete : cover odd even=true) : LeastStalemate 19 :=
  Ticket.minimum oddReference evenReference complete
theorem minimum_via_fast (complete : cover odd even=true) : LeastStalemate 19 :=
  Ticket.finish oddTables evenTables combined complete
#check minimum_if_covered
#print axioms referenceCertificate
#print axioms minimum_if_covered
#print axioms minimum_via_fast
end Replay
