import Branch17B00028
import Branch18B00184
open Chess Chess.Generator Chess.Generator.Scan Ticket
namespace Replay
def odd := Branch17B00028.rows
def even := Branch18B00184.rows
theorem oddAudit : Chess.Cpp.Victim.Audited odd Propose.pot := audits Branch17B00028.valid
theorem evenAudit : Chess.Cpp.Victim.Audited even Propose.pot := audits Branch18B00184.valid
#check Branch17B00028.count
#check Branch18B00184.count
#print axioms oddAudit
#print axioms evenAudit
theorem grid : BitSearch.Fast.Load.boardPrices BitSearch.geometry=true := by native_decide
theorem combined (coverage : cover odd even=true) : accelerated=true :=
  accelerated_join Branch17B00028.valid Branch18B00184.valid coverage grid
theorem finish (coverage : cover odd even=true) (s : SoundOn 17) (t : SoundOn 18) :
    LeastStalemate 19 := bitMinimum Branch17B00028.valid Branch18B00184.valid coverage s t
#print axioms finish
#print axioms combined
end Replay
