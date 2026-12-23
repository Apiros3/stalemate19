import RushAssembly
import SprintPacket2fd48510a6d26be06cda
import SprintPacketdf396c3d876604482a08
import SprintPacket0893d485d82df6925dc1
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintNode_18_4
private theorem validSprintPacket2fd48510a6d26be06cda : SprintPacket2fd48510a6d26be06cda.slices.all correct=true :=
  direct SprintPacket2fd48510a6d26be06cda.checked
theorem from0 : rangeOK (child [18, 4]) 0 6=true :=
  Sprint.Cert.select validSprintPacket2fd48510a6d26be06cda 0 (x:=⟨[18, 4], 0, 6⟩) rfl
private theorem validSprintPacketdf396c3d876604482a08 : SprintPacketdf396c3d876604482a08.slices.all correct=true :=
  direct SprintPacketdf396c3d876604482a08.checked
theorem from6 : rangeOK (child [18, 4]) 6 7=true :=
  Sprint.Cert.select validSprintPacketdf396c3d876604482a08 0 (x:=⟨[18, 4], 6, 7⟩) rfl
private theorem validSprintPacket0893d485d82df6925dc1 : SprintPacket0893d485d82df6925dc1.slices.all correct=true :=
  direct SprintPacket0893d485d82df6925dc1.checked
theorem from13 : rangeOK (child [18, 4]) 13 14=true :=
  Sprint.Cert.select validSprintPacket0893d485d82df6925dc1 0 (x:=⟨[18, 4], 13, 14⟩) rfl
theorem join0_13 : rangeOK (child [18, 4]) 0 13=true :=
  rangeJoin (f:=child [18, 4]) (base:=0) (i:=6) (j:=7) from0 from6
theorem join0_27 : rangeOK (child [18, 4]) 0 27=true :=
  rangeJoin (f:=child [18, 4]) (base:=0) (i:=13) (j:=14) join0_13 from13
theorem arity : Sprint.Cert.size [18, 4]=some 27 := by native_decide
theorem checked : Split.good 18 [4]=true :=
  assemble (n:=27) arity join0_27
#check checked
#print axioms checked
end SprintNode_18_4
