import RushAssembly
import SprintNode_18_0
import SprintPacket6d48383b40758e32c878
import SprintNode_18_2
import SprintNode_18_3
import SprintNode_18_4
import SprintPacketd5fd8b3f4ea8f80fdb6e
import SprintPacket7d18ab47bc39b23448b1
import SprintNode_18_8
import SprintPacketd770811d12d5b11dfcfd
import SprintPacketf26b8a1ec05f3ea8d397
import SprintPackete1ca6f633087d48fd3d2
import SprintPacketf84e005e0cd324e86825
import SprintPacket05e9849c62e9f071b4bd
import SprintPacketfd76608a0b02caa868af
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintForest
theorem from0 : rangeOK (child [18]) 0 1=true :=
  single (p:=[18]) (i:=0) SprintNode_18_0.checked
private theorem validSprintPacket6d48383b40758e32c878 : SprintPacket6d48383b40758e32c878.slices.all correct=true :=
  direct SprintPacket6d48383b40758e32c878.checked
theorem from1 : rangeOK (child [18]) 1 1=true :=
  Sprint.Cert.select validSprintPacket6d48383b40758e32c878 1 (x:=⟨[18], 1, 1⟩) rfl
theorem from2 : rangeOK (child [18]) 2 1=true :=
  single (p:=[18]) (i:=2) SprintNode_18_2.checked
theorem from3 : rangeOK (child [18]) 3 1=true :=
  single (p:=[18]) (i:=3) SprintNode_18_3.checked
theorem from4 : rangeOK (child [18]) 4 1=true :=
  single (p:=[18]) (i:=4) SprintNode_18_4.checked
private theorem validSprintPacketd5fd8b3f4ea8f80fdb6e : SprintPacketd5fd8b3f4ea8f80fdb6e.slices.all correct=true :=
  direct SprintPacketd5fd8b3f4ea8f80fdb6e.checked
theorem from5 : rangeOK (child [18]) 5 1=true :=
  Sprint.Cert.select validSprintPacketd5fd8b3f4ea8f80fdb6e 0 (x:=⟨[18], 5, 1⟩) rfl
private theorem validSprintPacket7d18ab47bc39b23448b1 : SprintPacket7d18ab47bc39b23448b1.slices.all correct=true :=
  direct SprintPacket7d18ab47bc39b23448b1.checked
theorem from6 : rangeOK (child [18]) 6 2=true :=
  Sprint.Cert.select validSprintPacket7d18ab47bc39b23448b1 0 (x:=⟨[18], 6, 2⟩) rfl
theorem from8 : rangeOK (child [18]) 8 1=true :=
  single (p:=[18]) (i:=8) SprintNode_18_8.checked
private theorem validSprintPacketd770811d12d5b11dfcfd : SprintPacketd770811d12d5b11dfcfd.slices.all correct=true :=
  direct SprintPacketd770811d12d5b11dfcfd.checked
theorem from9 : rangeOK (child [18]) 9 1=true :=
  Sprint.Cert.select validSprintPacketd770811d12d5b11dfcfd 0 (x:=⟨[18], 9, 1⟩) rfl
private theorem validSprintPacketf26b8a1ec05f3ea8d397 : SprintPacketf26b8a1ec05f3ea8d397.slices.all correct=true :=
  direct SprintPacketf26b8a1ec05f3ea8d397.checked
theorem from10 : rangeOK (child [18]) 10 1=true :=
  Sprint.Cert.select validSprintPacketf26b8a1ec05f3ea8d397 0 (x:=⟨[18], 10, 1⟩) rfl
private theorem validSprintPackete1ca6f633087d48fd3d2 : SprintPackete1ca6f633087d48fd3d2.slices.all correct=true :=
  direct SprintPackete1ca6f633087d48fd3d2.checked
theorem from11 : rangeOK (child [18]) 11 2=true :=
  Sprint.Cert.select validSprintPackete1ca6f633087d48fd3d2 0 (x:=⟨[18], 11, 2⟩) rfl
private theorem validSprintPacketf84e005e0cd324e86825 : SprintPacketf84e005e0cd324e86825.slices.all correct=true :=
  direct SprintPacketf84e005e0cd324e86825.checked
theorem from13 : rangeOK (child [18]) 13 1=true :=
  Sprint.Cert.select validSprintPacketf84e005e0cd324e86825 0 (x:=⟨[18], 13, 1⟩) rfl
private theorem validSprintPacket05e9849c62e9f071b4bd : SprintPacket05e9849c62e9f071b4bd.slices.all correct=true :=
  direct SprintPacket05e9849c62e9f071b4bd.checked
theorem from14 : rangeOK (child [18]) 14 3=true :=
  Sprint.Cert.select validSprintPacket05e9849c62e9f071b4bd 0 (x:=⟨[18], 14, 3⟩) rfl
private theorem validSprintPacketfd76608a0b02caa868af : SprintPacketfd76608a0b02caa868af.slices.all correct=true :=
  direct SprintPacketfd76608a0b02caa868af.checked
theorem from17 : rangeOK (child [18]) 17 6=true :=
  Sprint.Cert.select validSprintPacketfd76608a0b02caa868af 0 (x:=⟨[18], 17, 6⟩) rfl
theorem join0_2 : rangeOK (child [18]) 0 2=true :=
  rangeJoin (f:=child [18]) (base:=0) (i:=1) (j:=1) from0 from1
theorem join2_2 : rangeOK (child [18]) 2 2=true :=
  rangeJoin (f:=child [18]) (base:=2) (i:=1) (j:=1) from2 from3
theorem join4_2 : rangeOK (child [18]) 4 2=true :=
  rangeJoin (f:=child [18]) (base:=4) (i:=1) (j:=1) from4 from5
theorem join6_3 : rangeOK (child [18]) 6 3=true :=
  rangeJoin (f:=child [18]) (base:=6) (i:=2) (j:=1) from6 from8
theorem join9_2 : rangeOK (child [18]) 9 2=true :=
  rangeJoin (f:=child [18]) (base:=9) (i:=1) (j:=1) from9 from10
theorem join11_3 : rangeOK (child [18]) 11 3=true :=
  rangeJoin (f:=child [18]) (base:=11) (i:=2) (j:=1) from11 from13
theorem join14_9 : rangeOK (child [18]) 14 9=true :=
  rangeJoin (f:=child [18]) (base:=14) (i:=3) (j:=6) from14 from17
theorem join0_4 : rangeOK (child [18]) 0 4=true :=
  rangeJoin (f:=child [18]) (base:=0) (i:=2) (j:=2) join0_2 join2_2
theorem join4_5 : rangeOK (child [18]) 4 5=true :=
  rangeJoin (f:=child [18]) (base:=4) (i:=2) (j:=3) join4_2 join6_3
theorem join9_5 : rangeOK (child [18]) 9 5=true :=
  rangeJoin (f:=child [18]) (base:=9) (i:=2) (j:=3) join9_2 join11_3
theorem join0_9 : rangeOK (child [18]) 0 9=true :=
  rangeJoin (f:=child [18]) (base:=0) (i:=4) (j:=5) join0_4 join4_5
theorem join9_14 : rangeOK (child [18]) 9 14=true :=
  rangeJoin (f:=child [18]) (base:=9) (i:=5) (j:=9) join9_5 join14_9
theorem join0_23 : rangeOK (child [18]) 0 23=true :=
  rangeJoin (f:=child [18]) (base:=0) (i:=9) (j:=14) join0_9 join9_14
theorem arity : Sprint.Cert.size [18]=some 23 := by native_decide
theorem checked : Split.good 18 []=true :=
  assemble (n:=23) arity join0_23
#check checked
#print axioms checked
end SprintForest
