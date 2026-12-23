import Block17L00000
import Block17L00001
open Chess Chess.Generator Chess.Generator.Scan Ticket
namespace Branch17B00000
def rows := Block17L00000.rows ++ Block17L00001.rows
theorem valid : Pass .reference 17 rows := merge Block17L00000.valid Block17L00001.valid
theorem count : rows.length=256 := Quick.join_count Block17L00000.count Block17L00001.count
end Branch17B00000
