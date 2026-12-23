import Branch18B00000
import Branch18B00001
open Chess Chess.Generator Chess.Generator.Scan Ticket
namespace Branch18B00002
def rows := Branch18B00000.rows ++ Branch18B00001.rows
theorem valid : Pass .reference 18 rows := merge Branch18B00000.valid Branch18B00001.valid
theorem count : rows.length=512 := Quick.join_count Branch18B00000.count Branch18B00001.count
end Branch18B00002
