import Branch17B00002
import Branch18B00002
open Chess Chess.Generator Chess.Generator.Scan Ticket
namespace Replay
def odd := Branch17B00002.rows
def even := Branch18B00002.rows
theorem oddAudit : Chess.Cpp.Victim.Audited odd Propose.pot := audits Branch17B00002.valid
theorem evenAudit : Chess.Cpp.Victim.Audited even Propose.pot := audits Branch18B00002.valid
#check Branch17B00002.count
#check Branch18B00002.count
#print axioms oddAudit
#print axioms evenAudit
theorem finish (coverage : cover odd even=true) : LeastStalemate 19 :=
  Ticket.minimum Branch17B00002.valid Branch18B00002.valid coverage
#print axioms finish
end Replay
