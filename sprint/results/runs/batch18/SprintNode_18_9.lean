import SprintAssembly
import SprintPacket838e391ac0bb925768c1
import SprintPacketb76b367d957f44beb7b7
import SprintPacket91492b8d13bce40ad13a
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintNode_18_9
private theorem validSprintPacket838e391ac0bb925768c1 : SprintPacket838e391ac0bb925768c1.slices.all correct=true :=
  direct SprintPacket838e391ac0bb925768c1.checked
theorem from0 : rangeOK (child [18, 9]) 0 7=true :=
  Sprint.Cert.select validSprintPacket838e391ac0bb925768c1 0 (x:=⟨[18, 9], 0, 7⟩) rfl
private theorem validSprintPacketb76b367d957f44beb7b7 : SprintPacketb76b367d957f44beb7b7.slices.all correct=true :=
  direct SprintPacketb76b367d957f44beb7b7.checked
theorem from7 : rangeOK (child [18, 9]) 7 7=true :=
  Sprint.Cert.select validSprintPacketb76b367d957f44beb7b7 0 (x:=⟨[18, 9], 7, 7⟩) rfl
private theorem validSprintPacket91492b8d13bce40ad13a : SprintPacket91492b8d13bce40ad13a.slices.all correct=true :=
  direct SprintPacket91492b8d13bce40ad13a.checked
theorem from14 : rangeOK (child [18, 9]) 14 13=true :=
  Sprint.Cert.select validSprintPacket91492b8d13bce40ad13a 0 (x:=⟨[18, 9], 14, 13⟩) rfl
theorem join0_14 : rangeOK (child [18, 9]) 0 14=true :=
  rangeJoin (f:=child [18, 9]) (base:=0) (i:=7) (j:=7) from0 from7
theorem join0_27 : rangeOK (child [18, 9]) 0 27=true :=
  rangeJoin (f:=child [18, 9]) (base:=0) (i:=14) (j:=13) join0_14 from14
theorem arity : Sprint.Cert.size [18, 9]=some 27 := by native_decide
theorem checked : Split.good 18 [9]=true :=
  assemble (n:=27) arity join0_27
#check checked
#print axioms checked
end SprintNode_18_9
