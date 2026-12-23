import Branch17B00000
import Branch17B00001
open Chess Chess.Generator Chess.Generator.Scan Ticket
namespace Branch17B00002
def rows := Branch17B00000.rows ++ Branch17B00001.rows
theorem valid : Pass .reference 17 rows := merge Branch17B00000.valid Branch17B00001.valid
theorem count : rows.length=512 := Quick.join_count Branch17B00000.count Branch17B00001.count
end Branch17B00002
