import TicketLocal
import ForestNode_9_0_0_0_0
import ForestLeaf_9_0_0_0R1C12
import ForestLeaf_9_0_0_0R13C12
import ForestLeaf_9_0_0_0R25C9
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000
namespace Forest
private theorem single {f : Nat → Bool} {i : Nat} (h : f i=true) :
    rangeOK f i 1=true := by
  change (f i && true)=true
  rw [h]
  rfl
theorem child0 : rangeOK (inside [] [] 9 [0, 0, 0]) 0 1=true := by
  apply single
  exact ForestNode_9_0_0_0_0.checked
theorem join0_13 : rangeOK (inside [] [] 9 [0, 0, 0]) 0 13=true :=
  rangeJoin (f:=inside [] [] 9 [0, 0, 0]) (base:=0) (i:=1) (j:=12) child0 ForestLeaf_9_0_0_0R1C12.checked
theorem join13_21 : rangeOK (inside [] [] 9 [0, 0, 0]) 13 21=true :=
  rangeJoin (f:=inside [] [] 9 [0, 0, 0]) (base:=13) (i:=12) (j:=9) ForestLeaf_9_0_0_0R13C12.checked ForestLeaf_9_0_0_0R25C9.checked
theorem join0_34 : rangeOK (inside [] [] 9 [0, 0, 0]) 0 34=true :=
  rangeJoin (f:=inside [] [] 9 [0, 0, 0]) (base:=0) (i:=13) (j:=21) join0_13 join13_21
theorem arity : width 9 [0, 0, 0]=some 34 := by native_decide
theorem checked : part [] [] 9 [0, 0, 0] := combine (n:=34) arity join0_34
theorem anyArchive (a b : List Raw) : part a b 9 [0, 0, 0]=true := emptyPart checked _ _
#check checked
#print axioms checked
end Forest
