import TicketLocal
import ForestLeaf_9_0_0_0_0_3R0C9
import ForestNode_9_0_0_0_0_3_9
import ForestLeaf_9_0_0_0_0_3R10C9
import ForestLeaf_9_0_0_0_0_3R19C9
import ForestLeaf_9_0_0_0_0_3R28C1
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000
namespace Forest
private theorem single {f : Nat → Bool} {i : Nat} (h : f i=true) :
    rangeOK f i 1=true := by
  change (f i && true)=true
  rw [h]
  rfl
theorem child9 : rangeOK (inside [] [] 9 [0, 0, 0, 0, 3]) 9 1=true := by
  apply single
  exact ForestNode_9_0_0_0_0_3_9.checked
theorem join0_10 : rangeOK (inside [] [] 9 [0, 0, 0, 0, 3]) 0 10=true :=
  rangeJoin (f:=inside [] [] 9 [0, 0, 0, 0, 3]) (base:=0) (i:=9) (j:=1) ForestLeaf_9_0_0_0_0_3R0C9.checked child9
theorem join10_18 : rangeOK (inside [] [] 9 [0, 0, 0, 0, 3]) 10 18=true :=
  rangeJoin (f:=inside [] [] 9 [0, 0, 0, 0, 3]) (base:=10) (i:=9) (j:=9) ForestLeaf_9_0_0_0_0_3R10C9.checked ForestLeaf_9_0_0_0_0_3R19C9.checked
theorem join0_28 : rangeOK (inside [] [] 9 [0, 0, 0, 0, 3]) 0 28=true :=
  rangeJoin (f:=inside [] [] 9 [0, 0, 0, 0, 3]) (base:=0) (i:=10) (j:=18) join0_10 join10_18
theorem join0_29 : rangeOK (inside [] [] 9 [0, 0, 0, 0, 3]) 0 29=true :=
  rangeJoin (f:=inside [] [] 9 [0, 0, 0, 0, 3]) (base:=0) (i:=28) (j:=1) join0_28 ForestLeaf_9_0_0_0_0_3R28C1.checked
theorem arity : width 9 [0, 0, 0, 0, 3]=some 29 := by native_decide
theorem checked : part [] [] 9 [0, 0, 0, 0, 3] := combine (n:=29) arity join0_29
theorem anyArchive (a b : List Raw) : part a b 9 [0, 0, 0, 0, 3]=true := emptyPart checked _ _
#check checked
#print axioms checked
end Forest
