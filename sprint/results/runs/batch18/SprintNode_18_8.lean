import SprintAssembly
import SprintPacketfd93b83b871f674e29a4
import SprintPacketad4f1e0ba7ea9af49108
import SprintPacket1c84b826ad3e5d5fbf37
import SprintPacket81c8c9d2418a57f4e539
import SprintPacketb267db417209f97f1532
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintNode_18_8
private theorem validSprintPacketfd93b83b871f674e29a4 : SprintPacketfd93b83b871f674e29a4.slices.all correct=true :=
  direct SprintPacketfd93b83b871f674e29a4.checked
theorem from0 : rangeOK (child [18, 8]) 0 2=true :=
  Sprint.Cert.select validSprintPacketfd93b83b871f674e29a4 0 (x:=⟨[18, 8], 0, 2⟩) rfl
private theorem validSprintPacketad4f1e0ba7ea9af49108 : SprintPacketad4f1e0ba7ea9af49108.slices.all correct=true :=
  direct SprintPacketad4f1e0ba7ea9af49108.checked
theorem from2 : rangeOK (child [18, 8]) 2 5=true :=
  Sprint.Cert.select validSprintPacketad4f1e0ba7ea9af49108 0 (x:=⟨[18, 8], 2, 5⟩) rfl
private theorem validSprintPacket1c84b826ad3e5d5fbf37 : SprintPacket1c84b826ad3e5d5fbf37.slices.all correct=true :=
  direct SprintPacket1c84b826ad3e5d5fbf37.checked
theorem from7 : rangeOK (child [18, 8]) 7 1=true :=
  Sprint.Cert.select validSprintPacket1c84b826ad3e5d5fbf37 0 (x:=⟨[18, 8], 7, 1⟩) rfl
private theorem validSprintPacket81c8c9d2418a57f4e539 : SprintPacket81c8c9d2418a57f4e539.slices.all correct=true :=
  direct SprintPacket81c8c9d2418a57f4e539.checked
theorem from8 : rangeOK (child [18, 8]) 8 5=true :=
  Sprint.Cert.select validSprintPacket81c8c9d2418a57f4e539 0 (x:=⟨[18, 8], 8, 5⟩) rfl
private theorem validSprintPacketb267db417209f97f1532 : SprintPacketb267db417209f97f1532.slices.all correct=true :=
  direct SprintPacketb267db417209f97f1532.checked
theorem from13 : rangeOK (child [18, 8]) 13 14=true :=
  Sprint.Cert.select validSprintPacketb267db417209f97f1532 0 (x:=⟨[18, 8], 13, 14⟩) rfl
theorem join0_7 : rangeOK (child [18, 8]) 0 7=true :=
  rangeJoin (f:=child [18, 8]) (base:=0) (i:=2) (j:=5) from0 from2
theorem join7_6 : rangeOK (child [18, 8]) 7 6=true :=
  rangeJoin (f:=child [18, 8]) (base:=7) (i:=1) (j:=5) from7 from8
theorem join0_13 : rangeOK (child [18, 8]) 0 13=true :=
  rangeJoin (f:=child [18, 8]) (base:=0) (i:=7) (j:=6) join0_7 join7_6
theorem join0_27 : rangeOK (child [18, 8]) 0 27=true :=
  rangeJoin (f:=child [18, 8]) (base:=0) (i:=13) (j:=14) join0_13 from13
theorem arity : Sprint.Cert.size [18, 8]=some 27 := by native_decide
theorem checked : Split.good 18 [8]=true :=
  assemble (n:=27) arity join0_27
#check checked
#print axioms checked
end SprintNode_18_8
