import SprintAssembly
import SprintPacketa452a74cd22baf0dde63
import SprintPacket3e214fc21017be4ebd48
import SprintPacket309685f5a8309e4a92c3
import SprintPacket9b7350bfd263081610e6
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintNode_18_3
private theorem validSprintPacketa452a74cd22baf0dde63 : SprintPacketa452a74cd22baf0dde63.slices.all correct=true :=
  direct SprintPacketa452a74cd22baf0dde63.checked
theorem from0 : rangeOK (child [18, 3]) 0 3=true :=
  Sprint.Cert.select validSprintPacketa452a74cd22baf0dde63 0 (x:=⟨[18, 3], 0, 3⟩) rfl
private theorem validSprintPacket3e214fc21017be4ebd48 : SprintPacket3e214fc21017be4ebd48.slices.all correct=true :=
  direct SprintPacket3e214fc21017be4ebd48.checked
theorem from3 : rangeOK (child [18, 3]) 3 3=true :=
  Sprint.Cert.select validSprintPacket3e214fc21017be4ebd48 0 (x:=⟨[18, 3], 3, 3⟩) rfl
theorem from6 : rangeOK (child [18, 3]) 6 1=true :=
  Sprint.Cert.select validSprintPacket3e214fc21017be4ebd48 1 (x:=⟨[18, 3], 6, 1⟩) rfl
private theorem validSprintPacket309685f5a8309e4a92c3 : SprintPacket309685f5a8309e4a92c3.slices.all correct=true :=
  direct SprintPacket309685f5a8309e4a92c3.checked
theorem from7 : rangeOK (child [18, 3]) 7 5=true :=
  Sprint.Cert.select validSprintPacket309685f5a8309e4a92c3 0 (x:=⟨[18, 3], 7, 5⟩) rfl
private theorem validSprintPacket9b7350bfd263081610e6 : SprintPacket9b7350bfd263081610e6.slices.all correct=true :=
  direct SprintPacket9b7350bfd263081610e6.checked
theorem from12 : rangeOK (child [18, 3]) 12 8=true :=
  Sprint.Cert.select validSprintPacket9b7350bfd263081610e6 0 (x:=⟨[18, 3], 12, 8⟩) rfl
theorem from20 : rangeOK (child [18, 3]) 20 7=true :=
  Sprint.Cert.select validSprintPacket9b7350bfd263081610e6 1 (x:=⟨[18, 3], 20, 7⟩) rfl
theorem join0_6 : rangeOK (child [18, 3]) 0 6=true :=
  rangeJoin (f:=child [18, 3]) (base:=0) (i:=3) (j:=3) from0 from3
theorem join6_6 : rangeOK (child [18, 3]) 6 6=true :=
  rangeJoin (f:=child [18, 3]) (base:=6) (i:=1) (j:=5) from6 from7
theorem join12_15 : rangeOK (child [18, 3]) 12 15=true :=
  rangeJoin (f:=child [18, 3]) (base:=12) (i:=8) (j:=7) from12 from20
theorem join0_12 : rangeOK (child [18, 3]) 0 12=true :=
  rangeJoin (f:=child [18, 3]) (base:=0) (i:=6) (j:=6) join0_6 join6_6
theorem join0_27 : rangeOK (child [18, 3]) 0 27=true :=
  rangeJoin (f:=child [18, 3]) (base:=0) (i:=12) (j:=15) join0_12 join12_15
theorem arity : Sprint.Cert.size [18, 3]=some 27 := by native_decide
theorem checked : Split.good 18 [3]=true :=
  assemble (n:=27) arity join0_27
#check checked
#print axioms checked
end SprintNode_18_3
