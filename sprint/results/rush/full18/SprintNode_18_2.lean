import RushAssembly
import SprintPacketc65d877f48a7e6244867
import SprintPacket083458c650fba32d0222
import SprintPacketcbfb7ca2043d9dbb19c9
import SprintPacket76452a21aea931702e24
import SprintPacket0007046a7f2856d42b8c
import SprintPacket97eb5cd2d875c5637a16
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintNode_18_2
private theorem validSprintPacketc65d877f48a7e6244867 : SprintPacketc65d877f48a7e6244867.slices.all correct=true :=
  direct SprintPacketc65d877f48a7e6244867.checked
theorem from0 : rangeOK (child [18, 2]) 0 2=true :=
  Sprint.Cert.select validSprintPacketc65d877f48a7e6244867 0 (x:=⟨[18, 2], 0, 2⟩) rfl
private theorem validSprintPacket083458c650fba32d0222 : SprintPacket083458c650fba32d0222.slices.all correct=true :=
  direct SprintPacket083458c650fba32d0222.checked
theorem from2 : rangeOK (child [18, 2]) 2 5=true :=
  Sprint.Cert.select validSprintPacket083458c650fba32d0222 0 (x:=⟨[18, 2], 2, 5⟩) rfl
private theorem validSprintPacketcbfb7ca2043d9dbb19c9 : SprintPacketcbfb7ca2043d9dbb19c9.slices.all correct=true :=
  direct SprintPacketcbfb7ca2043d9dbb19c9.checked
theorem from7 : rangeOK (child [18, 2]) 7 1=true :=
  Sprint.Cert.select validSprintPacketcbfb7ca2043d9dbb19c9 0 (x:=⟨[18, 2], 7, 1⟩) rfl
private theorem validSprintPacket76452a21aea931702e24 : SprintPacket76452a21aea931702e24.slices.all correct=true :=
  direct SprintPacket76452a21aea931702e24.checked
theorem from8 : rangeOK (child [18, 2]) 8 3=true :=
  Sprint.Cert.select validSprintPacket76452a21aea931702e24 0 (x:=⟨[18, 2], 8, 3⟩) rfl
private theorem validSprintPacket0007046a7f2856d42b8c : SprintPacket0007046a7f2856d42b8c.slices.all correct=true :=
  direct SprintPacket0007046a7f2856d42b8c.checked
theorem from11 : rangeOK (child [18, 2]) 11 7=true :=
  Sprint.Cert.select validSprintPacket0007046a7f2856d42b8c 0 (x:=⟨[18, 2], 11, 7⟩) rfl
private theorem validSprintPacket97eb5cd2d875c5637a16 : SprintPacket97eb5cd2d875c5637a16.slices.all correct=true :=
  direct SprintPacket97eb5cd2d875c5637a16.checked
theorem from18 : rangeOK (child [18, 2]) 18 10=true :=
  Sprint.Cert.select validSprintPacket97eb5cd2d875c5637a16 0 (x:=⟨[18, 2], 18, 10⟩) rfl
theorem join0_7 : rangeOK (child [18, 2]) 0 7=true :=
  rangeJoin (f:=child [18, 2]) (base:=0) (i:=2) (j:=5) from0 from2
theorem join7_4 : rangeOK (child [18, 2]) 7 4=true :=
  rangeJoin (f:=child [18, 2]) (base:=7) (i:=1) (j:=3) from7 from8
theorem join11_17 : rangeOK (child [18, 2]) 11 17=true :=
  rangeJoin (f:=child [18, 2]) (base:=11) (i:=7) (j:=10) from11 from18
theorem join0_11 : rangeOK (child [18, 2]) 0 11=true :=
  rangeJoin (f:=child [18, 2]) (base:=0) (i:=7) (j:=4) join0_7 join7_4
theorem join0_28 : rangeOK (child [18, 2]) 0 28=true :=
  rangeJoin (f:=child [18, 2]) (base:=0) (i:=11) (j:=17) join0_11 join11_17
theorem arity : Sprint.Cert.size [18, 2]=some 28 := by native_decide
theorem checked : Split.good 18 [2]=true :=
  assemble (n:=28) arity join0_28
#check checked
#print axioms checked
end SprintNode_18_2
