import SprintAssembly
import SprintNode_18_0
import SprintPacket6d48383b40758e32c878
import SprintNode_18_2
import SprintNode_18_3
import SprintNode_18_4
import SprintNode_18_5
import SprintPacket7d18ab47bc39b23448b1
import SprintNode_18_8
import SprintNode_18_9
import SprintNode_18_10
import SprintPacketc36a55c8a6b1d4b3bae3
import SprintNode_18_13
import SprintPacket80b6e6f9e584860533ba
import SprintPacket11457c68255187f5f5df
import SprintPacketd4560d82c8bc2cb80321
import SprintPacket0813b274e2a1b3e2cb59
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
theorem from5 : rangeOK (child [18]) 5 1=true :=
  single (p:=[18]) (i:=5) SprintNode_18_5.checked
private theorem validSprintPacket7d18ab47bc39b23448b1 : SprintPacket7d18ab47bc39b23448b1.slices.all correct=true :=
  direct SprintPacket7d18ab47bc39b23448b1.checked
theorem from6 : rangeOK (child [18]) 6 2=true :=
  Sprint.Cert.select validSprintPacket7d18ab47bc39b23448b1 0 (x:=⟨[18], 6, 2⟩) rfl
theorem from8 : rangeOK (child [18]) 8 1=true :=
  single (p:=[18]) (i:=8) SprintNode_18_8.checked
theorem from9 : rangeOK (child [18]) 9 1=true :=
  single (p:=[18]) (i:=9) SprintNode_18_9.checked
theorem from10 : rangeOK (child [18]) 10 1=true :=
  single (p:=[18]) (i:=10) SprintNode_18_10.checked
private theorem validSprintPacketc36a55c8a6b1d4b3bae3 : SprintPacketc36a55c8a6b1d4b3bae3.slices.all correct=true :=
  direct SprintPacketc36a55c8a6b1d4b3bae3.checked
theorem from11 : rangeOK (child [18]) 11 2=true :=
  Sprint.Cert.select validSprintPacketc36a55c8a6b1d4b3bae3 1 (x:=⟨[18], 11, 2⟩) rfl
theorem from13 : rangeOK (child [18]) 13 1=true :=
  single (p:=[18]) (i:=13) SprintNode_18_13.checked
private theorem validSprintPacket80b6e6f9e584860533ba : SprintPacket80b6e6f9e584860533ba.slices.all correct=true :=
  direct SprintPacket80b6e6f9e584860533ba.checked
theorem from14 : rangeOK (child [18]) 14 1=true :=
  Sprint.Cert.select validSprintPacket80b6e6f9e584860533ba 1 (x:=⟨[18], 14, 1⟩) rfl
private theorem validSprintPacket11457c68255187f5f5df : SprintPacket11457c68255187f5f5df.slices.all correct=true :=
  direct SprintPacket11457c68255187f5f5df.checked
theorem from15 : rangeOK (child [18]) 15 2=true :=
  Sprint.Cert.select validSprintPacket11457c68255187f5f5df 0 (x:=⟨[18], 15, 2⟩) rfl
private theorem validSprintPacketd4560d82c8bc2cb80321 : SprintPacketd4560d82c8bc2cb80321.slices.all correct=true :=
  direct SprintPacketd4560d82c8bc2cb80321.checked
theorem from17 : rangeOK (child [18]) 17 2=true :=
  Sprint.Cert.select validSprintPacketd4560d82c8bc2cb80321 0 (x:=⟨[18], 17, 2⟩) rfl
private theorem validSprintPacket0813b274e2a1b3e2cb59 : SprintPacket0813b274e2a1b3e2cb59.slices.all correct=true :=
  direct SprintPacket0813b274e2a1b3e2cb59.checked
theorem from19 : rangeOK (child [18]) 19 4=true :=
  Sprint.Cert.select validSprintPacket0813b274e2a1b3e2cb59 0 (x:=⟨[18], 19, 4⟩) rfl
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
theorem join14_3 : rangeOK (child [18]) 14 3=true :=
  rangeJoin (f:=child [18]) (base:=14) (i:=1) (j:=2) from14 from15
theorem join17_6 : rangeOK (child [18]) 17 6=true :=
  rangeJoin (f:=child [18]) (base:=17) (i:=2) (j:=4) from17 from19
theorem join0_4 : rangeOK (child [18]) 0 4=true :=
  rangeJoin (f:=child [18]) (base:=0) (i:=2) (j:=2) join0_2 join2_2
theorem join4_5 : rangeOK (child [18]) 4 5=true :=
  rangeJoin (f:=child [18]) (base:=4) (i:=2) (j:=3) join4_2 join6_3
theorem join9_5 : rangeOK (child [18]) 9 5=true :=
  rangeJoin (f:=child [18]) (base:=9) (i:=2) (j:=3) join9_2 join11_3
theorem join14_9 : rangeOK (child [18]) 14 9=true :=
  rangeJoin (f:=child [18]) (base:=14) (i:=3) (j:=6) join14_3 join17_6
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
