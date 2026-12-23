import TicketLocal
import ForestLeaf_9_0_0_0_0_3_9R0C12
import ForestLeaf_9_0_0_0_0_3_9R12C6
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000
namespace ForestNode_9_0_0_0_0_3_9
theorem join0_18 : rangeOK (inside [] [] 9 [0, 0, 0, 0, 3, 9]) 0 18=true :=
  rangeJoin (f:=inside [] [] 9 [0, 0, 0, 0, 3, 9]) (base:=0) (i:=12) (j:=6) ForestLeaf_9_0_0_0_0_3_9R0C12.checked ForestLeaf_9_0_0_0_0_3_9R12C6.checked
theorem arity : width 9 [0, 0, 0, 0, 3, 9]=some 18 := by native_decide
theorem checked : part [] [] 9 [0, 0, 0, 0, 3, 9] := combine (n:=18) arity join0_18
theorem anyArchive (a b : List Raw) : part a b 9 [0, 0, 0, 0, 3, 9]=true := emptyPart checked _ _
#check checked
#print axioms checked
end ForestNode_9_0_0_0_0_3_9
