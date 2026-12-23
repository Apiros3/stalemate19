import Block17L00002
import Block17L00003
open Chess Chess.Generator Chess.Generator.Scan Ticket
namespace Branch17B00001
def rows := Block17L00002.rows ++ Block17L00003.rows
theorem valid : Pass .reference 17 rows := merge Block17L00002.valid Block17L00003.valid
theorem count : rows.length=256 := Quick.join_count Block17L00002.count Block17L00003.count
end Branch17B00001
