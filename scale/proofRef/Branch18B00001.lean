import Block18L00002
import Block18L00003
open Chess Chess.Generator Chess.Generator.Scan Ticket
namespace Branch18B00001
def rows := Block18L00002.rows ++ Block18L00003.rows
theorem valid : Pass .reference 18 rows := merge Block18L00002.valid Block18L00003.valid
theorem count : rows.length=256 := Quick.join_count Block18L00002.count Block18L00003.count
end Branch18B00001
