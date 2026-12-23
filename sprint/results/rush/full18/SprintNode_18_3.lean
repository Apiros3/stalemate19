import RushAssembly
import SprintPacket96dee4027b5f1f205a12
import SprintPacket00358bb6253c81a36388
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintNode_18_3
private theorem validSprintPacket96dee4027b5f1f205a12 : SprintPacket96dee4027b5f1f205a12.slices.all correct=true :=
  direct SprintPacket96dee4027b5f1f205a12.checked
theorem from0 : rangeOK (child [18, 3]) 0 7=true :=
  Sprint.Cert.select validSprintPacket96dee4027b5f1f205a12 0 (x:=⟨[18, 3], 0, 7⟩) rfl
private theorem validSprintPacket00358bb6253c81a36388 : SprintPacket00358bb6253c81a36388.slices.all correct=true :=
  direct SprintPacket00358bb6253c81a36388.checked
theorem from7 : rangeOK (child [18, 3]) 7 15=true :=
  Sprint.Cert.select validSprintPacket00358bb6253c81a36388 0 (x:=⟨[18, 3], 7, 15⟩) rfl
theorem from22 : rangeOK (child [18, 3]) 22 5=true :=
  Sprint.Cert.select validSprintPacket00358bb6253c81a36388 1 (x:=⟨[18, 3], 22, 5⟩) rfl
theorem join0_22 : rangeOK (child [18, 3]) 0 22=true :=
  rangeJoin (f:=child [18, 3]) (base:=0) (i:=7) (j:=15) from0 from7
theorem join0_27 : rangeOK (child [18, 3]) 0 27=true :=
  rangeJoin (f:=child [18, 3]) (base:=0) (i:=22) (j:=5) join0_22 from22
theorem arity : Sprint.Cert.size [18, 3]=some 27 := by native_decide
theorem checked : Split.good 18 [3]=true :=
  assemble (n:=27) arity join0_27
#check checked
#print axioms checked
end SprintNode_18_3
