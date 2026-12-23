import TicketLocal
import TicketQuick
open Chess Chess.Generator Chess.Generator.Scan Ticket
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000
namespace Specific
def path := [0,7,6,14,0,17,21,12]
def text := "-1 1 -1 -1 4 5 -1 -1 -1 9 17 11 -1 13 46 54 0 1 2082 4611686018463039488 1 1 0\n-1 -1 2 -1 4 5 -1 -1 -1 9 17 11 -1 13 46 54 0 1 2080 4611686018463039488 1 1 0"
def rows := data text
theorem auditsAndSearch : Quick.check .bitboard 18 2 text=true := by native_decide
theorem negative : Pass .bitboard 18 rows := Quick.certify auditsAndSearch
theorem covers : part [] rows 8 path=true := by native_decide
theorem lift {a b : List Chess.Cpp.Raw} (h : rows ⊆ b) : part a b 8 path=true :=
  liftPart (List.nil_subset _) h covers
#print axioms covers
#print axioms negative
end Specific
