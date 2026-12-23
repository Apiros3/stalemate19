import SprintAssembly
import SprintPacketb6020e09c9f38acdf063
import SprintPacket6a898ac90a73a8f79920
import SprintPacket76984668113b77116010
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintNode_18_5
private theorem validSprintPacketb6020e09c9f38acdf063 : SprintPacketb6020e09c9f38acdf063.slices.all correct=true :=
  direct SprintPacketb6020e09c9f38acdf063.checked
theorem from0 : rangeOK (child [18, 5]) 0 6=true :=
  Sprint.Cert.select validSprintPacketb6020e09c9f38acdf063 0 (x:=⟨[18, 5], 0, 6⟩) rfl
private theorem validSprintPacket6a898ac90a73a8f79920 : SprintPacket6a898ac90a73a8f79920.slices.all correct=true :=
  direct SprintPacket6a898ac90a73a8f79920.checked
theorem from6 : rangeOK (child [18, 5]) 6 6=true :=
  Sprint.Cert.select validSprintPacket6a898ac90a73a8f79920 0 (x:=⟨[18, 5], 6, 6⟩) rfl
private theorem validSprintPacket76984668113b77116010 : SprintPacket76984668113b77116010.slices.all correct=true :=
  direct SprintPacket76984668113b77116010.checked
theorem from12 : rangeOK (child [18, 5]) 12 15=true :=
  Sprint.Cert.select validSprintPacket76984668113b77116010 0 (x:=⟨[18, 5], 12, 15⟩) rfl
theorem join0_12 : rangeOK (child [18, 5]) 0 12=true :=
  rangeJoin (f:=child [18, 5]) (base:=0) (i:=6) (j:=6) from0 from6
theorem join0_27 : rangeOK (child [18, 5]) 0 27=true :=
  rangeJoin (f:=child [18, 5]) (base:=0) (i:=12) (j:=15) join0_12 from12
theorem arity : Sprint.Cert.size [18, 5]=some 27 := by native_decide
theorem checked : Split.good 18 [5]=true :=
  assemble (n:=27) arity join0_27
#check checked
#print axioms checked
end SprintNode_18_5
