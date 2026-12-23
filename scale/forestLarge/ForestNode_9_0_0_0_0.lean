import TicketLocal
import ForestLeaf_9_0_0_0_0R0C3
import ForestNode_9_0_0_0_0_3
import ForestLeaf_9_0_0_0_0R4C12
import ForestLeaf_9_0_0_0_0R16C12
import ForestLeaf_9_0_0_0_0R28C6
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000
namespace ForestNode_9_0_0_0_0
private theorem single {f : Nat → Bool} {i : Nat} (h : f i=true) :
    rangeOK f i 1=true := by
  change (f i && true)=true
  rw [h]
  rfl
theorem child3 : rangeOK (inside [] [] 9 [0, 0, 0, 0]) 3 1=true := by
  apply single
  exact ForestNode_9_0_0_0_0_3.checked
theorem join0_4 : rangeOK (inside [] [] 9 [0, 0, 0, 0]) 0 4=true :=
  rangeJoin (f:=inside [] [] 9 [0, 0, 0, 0]) (base:=0) (i:=3) (j:=1) ForestLeaf_9_0_0_0_0R0C3.checked child3
theorem join4_24 : rangeOK (inside [] [] 9 [0, 0, 0, 0]) 4 24=true :=
  rangeJoin (f:=inside [] [] 9 [0, 0, 0, 0]) (base:=4) (i:=12) (j:=12) ForestLeaf_9_0_0_0_0R4C12.checked ForestLeaf_9_0_0_0_0R16C12.checked
theorem join0_28 : rangeOK (inside [] [] 9 [0, 0, 0, 0]) 0 28=true :=
  rangeJoin (f:=inside [] [] 9 [0, 0, 0, 0]) (base:=0) (i:=4) (j:=24) join0_4 join4_24
theorem join0_34 : rangeOK (inside [] [] 9 [0, 0, 0, 0]) 0 34=true :=
  rangeJoin (f:=inside [] [] 9 [0, 0, 0, 0]) (base:=0) (i:=28) (j:=6) join0_28 ForestLeaf_9_0_0_0_0R28C6.checked
theorem arity : width 9 [0, 0, 0, 0]=some 34 := by native_decide
theorem checked : part [] [] 9 [0, 0, 0, 0] := combine (n:=34) arity join0_34
theorem anyArchive (a b : List Raw) : part a b 9 [0, 0, 0, 0]=true := emptyPart checked _ _
#check checked
#print axioms checked
end ForestNode_9_0_0_0_0
