import SprintAssembly
import SprintPacket7cf8ca7a58dacb41e1f8
import SprintPacket6eb7bd118f0089b0e3e5
import SprintPacket331fe7e5bc4e4de4a3db
import SprintPacketcbfb7ca2043d9dbb19c9
import SprintPacket0bfd3a9808e0606693ab
import SprintPacket73f8e914d8c4b4f69c8f
import SprintPacketdb8bb4993f1958818a70
import SprintPackete14fd3d50d981e5128af
import SprintPacket5cc44741deffa121b105
import SprintPacket97eb5cd2d875c5637a16
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintNode_18_2
private theorem validSprintPacket7cf8ca7a58dacb41e1f8 : SprintPacket7cf8ca7a58dacb41e1f8.slices.all correct=true :=
  direct SprintPacket7cf8ca7a58dacb41e1f8.checked
theorem from0 : rangeOK (child [18, 2]) 0 1=true :=
  Sprint.Cert.select validSprintPacket7cf8ca7a58dacb41e1f8 0 (x:=⟨[18, 2], 0, 1⟩) rfl
private theorem validSprintPacket6eb7bd118f0089b0e3e5 : SprintPacket6eb7bd118f0089b0e3e5.slices.all correct=true :=
  direct SprintPacket6eb7bd118f0089b0e3e5.checked
theorem from1 : rangeOK (child [18, 2]) 1 2=true :=
  Sprint.Cert.select validSprintPacket6eb7bd118f0089b0e3e5 0 (x:=⟨[18, 2], 1, 2⟩) rfl
private theorem validSprintPacket331fe7e5bc4e4de4a3db : SprintPacket331fe7e5bc4e4de4a3db.slices.all correct=true :=
  direct SprintPacket331fe7e5bc4e4de4a3db.checked
theorem from3 : rangeOK (child [18, 2]) 3 4=true :=
  Sprint.Cert.select validSprintPacket331fe7e5bc4e4de4a3db 0 (x:=⟨[18, 2], 3, 4⟩) rfl
private theorem validSprintPacketcbfb7ca2043d9dbb19c9 : SprintPacketcbfb7ca2043d9dbb19c9.slices.all correct=true :=
  direct SprintPacketcbfb7ca2043d9dbb19c9.checked
theorem from7 : rangeOK (child [18, 2]) 7 1=true :=
  Sprint.Cert.select validSprintPacketcbfb7ca2043d9dbb19c9 0 (x:=⟨[18, 2], 7, 1⟩) rfl
private theorem validSprintPacket0bfd3a9808e0606693ab : SprintPacket0bfd3a9808e0606693ab.slices.all correct=true :=
  direct SprintPacket0bfd3a9808e0606693ab.checked
theorem from8 : rangeOK (child [18, 2]) 8 1=true :=
  Sprint.Cert.select validSprintPacket0bfd3a9808e0606693ab 0 (x:=⟨[18, 2], 8, 1⟩) rfl
private theorem validSprintPacket73f8e914d8c4b4f69c8f : SprintPacket73f8e914d8c4b4f69c8f.slices.all correct=true :=
  direct SprintPacket73f8e914d8c4b4f69c8f.checked
theorem from9 : rangeOK (child [18, 2]) 9 1=true :=
  Sprint.Cert.select validSprintPacket73f8e914d8c4b4f69c8f 0 (x:=⟨[18, 2], 9, 1⟩) rfl
private theorem validSprintPacketdb8bb4993f1958818a70 : SprintPacketdb8bb4993f1958818a70.slices.all correct=true :=
  direct SprintPacketdb8bb4993f1958818a70.checked
theorem from10 : rangeOK (child [18, 2]) 10 3=true :=
  Sprint.Cert.select validSprintPacketdb8bb4993f1958818a70 0 (x:=⟨[18, 2], 10, 3⟩) rfl
private theorem validSprintPackete14fd3d50d981e5128af : SprintPackete14fd3d50d981e5128af.slices.all correct=true :=
  direct SprintPackete14fd3d50d981e5128af.checked
theorem from13 : rangeOK (child [18, 2]) 13 1=true :=
  Sprint.Cert.select validSprintPackete14fd3d50d981e5128af 0 (x:=⟨[18, 2], 13, 1⟩) rfl
private theorem validSprintPacket5cc44741deffa121b105 : SprintPacket5cc44741deffa121b105.slices.all correct=true :=
  direct SprintPacket5cc44741deffa121b105.checked
theorem from14 : rangeOK (child [18, 2]) 14 4=true :=
  Sprint.Cert.select validSprintPacket5cc44741deffa121b105 0 (x:=⟨[18, 2], 14, 4⟩) rfl
private theorem validSprintPacket97eb5cd2d875c5637a16 : SprintPacket97eb5cd2d875c5637a16.slices.all correct=true :=
  direct SprintPacket97eb5cd2d875c5637a16.checked
theorem from18 : rangeOK (child [18, 2]) 18 10=true :=
  Sprint.Cert.select validSprintPacket97eb5cd2d875c5637a16 0 (x:=⟨[18, 2], 18, 10⟩) rfl
theorem join0_3 : rangeOK (child [18, 2]) 0 3=true :=
  rangeJoin (f:=child [18, 2]) (base:=0) (i:=1) (j:=2) from0 from1
theorem join3_5 : rangeOK (child [18, 2]) 3 5=true :=
  rangeJoin (f:=child [18, 2]) (base:=3) (i:=4) (j:=1) from3 from7
theorem join8_2 : rangeOK (child [18, 2]) 8 2=true :=
  rangeJoin (f:=child [18, 2]) (base:=8) (i:=1) (j:=1) from8 from9
theorem join10_4 : rangeOK (child [18, 2]) 10 4=true :=
  rangeJoin (f:=child [18, 2]) (base:=10) (i:=3) (j:=1) from10 from13
theorem join14_14 : rangeOK (child [18, 2]) 14 14=true :=
  rangeJoin (f:=child [18, 2]) (base:=14) (i:=4) (j:=10) from14 from18
theorem join0_8 : rangeOK (child [18, 2]) 0 8=true :=
  rangeJoin (f:=child [18, 2]) (base:=0) (i:=3) (j:=5) join0_3 join3_5
theorem join8_6 : rangeOK (child [18, 2]) 8 6=true :=
  rangeJoin (f:=child [18, 2]) (base:=8) (i:=2) (j:=4) join8_2 join10_4
theorem join0_14 : rangeOK (child [18, 2]) 0 14=true :=
  rangeJoin (f:=child [18, 2]) (base:=0) (i:=8) (j:=6) join0_8 join8_6
theorem join0_28 : rangeOK (child [18, 2]) 0 28=true :=
  rangeJoin (f:=child [18, 2]) (base:=0) (i:=14) (j:=14) join0_14 join14_14
theorem arity : Sprint.Cert.size [18, 2]=some 28 := by native_decide
theorem checked : Split.good 18 [2]=true :=
  assemble (n:=28) arity join0_28
#check checked
#print axioms checked
end SprintNode_18_2
