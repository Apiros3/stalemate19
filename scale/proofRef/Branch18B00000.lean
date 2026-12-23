import Block18L00000
import Block18L00001
open Chess Chess.Generator Chess.Generator.Scan Ticket
namespace Branch18B00000
def rows := Block18L00000.rows ++ Block18L00001.rows
theorem valid : Pass .reference 18 rows := merge Block18L00000.valid Block18L00001.valid
theorem count : rows.length=256 := Quick.join_count Block18L00000.count Block18L00001.count
end Branch18B00000
