import RushAssembly
import SprintPacket5e247f2df22f6e1ae222
import SprintPacketa939fec16593acf60d61
import SprintPacketafaa03c5b54fb7a88138
import SprintPacketaf338ffbebfd5350056b
import SprintPacketb027913f7e8f91889390
import SprintPacket6d48383b40758e32c878
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintNode_18_0
private theorem validSprintPacket5e247f2df22f6e1ae222 : SprintPacket5e247f2df22f6e1ae222.slices.all correct=true :=
  direct SprintPacket5e247f2df22f6e1ae222.checked
theorem from0 : rangeOK (child [18, 0]) 0 2=true :=
  Sprint.Cert.select validSprintPacket5e247f2df22f6e1ae222 0 (x:=⟨[18, 0], 0, 2⟩) rfl
private theorem validSprintPacketa939fec16593acf60d61 : SprintPacketa939fec16593acf60d61.slices.all correct=true :=
  direct SprintPacketa939fec16593acf60d61.checked
theorem from2 : rangeOK (child [18, 0]) 2 5=true :=
  Sprint.Cert.select validSprintPacketa939fec16593acf60d61 0 (x:=⟨[18, 0], 2, 5⟩) rfl
private theorem validSprintPacketafaa03c5b54fb7a88138 : SprintPacketafaa03c5b54fb7a88138.slices.all correct=true :=
  direct SprintPacketafaa03c5b54fb7a88138.checked
theorem from7 : rangeOK (child [18, 0]) 7 1=true :=
  Sprint.Cert.select validSprintPacketafaa03c5b54fb7a88138 0 (x:=⟨[18, 0], 7, 1⟩) rfl
private theorem validSprintPacketaf338ffbebfd5350056b : SprintPacketaf338ffbebfd5350056b.slices.all correct=true :=
  direct SprintPacketaf338ffbebfd5350056b.checked
theorem from8 : rangeOK (child [18, 0]) 8 3=true :=
  Sprint.Cert.select validSprintPacketaf338ffbebfd5350056b 0 (x:=⟨[18, 0], 8, 3⟩) rfl
private theorem validSprintPacketb027913f7e8f91889390 : SprintPacketb027913f7e8f91889390.slices.all correct=true :=
  direct SprintPacketb027913f7e8f91889390.checked
theorem from11 : rangeOK (child [18, 0]) 11 7=true :=
  Sprint.Cert.select validSprintPacketb027913f7e8f91889390 0 (x:=⟨[18, 0], 11, 7⟩) rfl
private theorem validSprintPacket6d48383b40758e32c878 : SprintPacket6d48383b40758e32c878.slices.all correct=true :=
  direct SprintPacket6d48383b40758e32c878.checked
theorem from18 : rangeOK (child [18, 0]) 18 10=true :=
  Sprint.Cert.select validSprintPacket6d48383b40758e32c878 0 (x:=⟨[18, 0], 18, 10⟩) rfl
theorem join0_7 : rangeOK (child [18, 0]) 0 7=true :=
  rangeJoin (f:=child [18, 0]) (base:=0) (i:=2) (j:=5) from0 from2
theorem join7_4 : rangeOK (child [18, 0]) 7 4=true :=
  rangeJoin (f:=child [18, 0]) (base:=7) (i:=1) (j:=3) from7 from8
theorem join11_17 : rangeOK (child [18, 0]) 11 17=true :=
  rangeJoin (f:=child [18, 0]) (base:=11) (i:=7) (j:=10) from11 from18
theorem join0_11 : rangeOK (child [18, 0]) 0 11=true :=
  rangeJoin (f:=child [18, 0]) (base:=0) (i:=7) (j:=4) join0_7 join7_4
theorem join0_28 : rangeOK (child [18, 0]) 0 28=true :=
  rangeJoin (f:=child [18, 0]) (base:=0) (i:=11) (j:=17) join0_11 join11_17
theorem arity : Sprint.Cert.size [18, 0]=some 28 := by native_decide
theorem checked : Split.good 18 [0]=true :=
  assemble (n:=28) arity join0_28
#check checked
#print axioms checked
end SprintNode_18_0
