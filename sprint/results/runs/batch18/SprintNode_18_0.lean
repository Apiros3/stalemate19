import SprintAssembly
import SprintPackete4b0a54561782f4e7d24
import SprintPacketa190eb88312e2babd748
import SprintPacketccf2e271bafb944d8171
import SprintPacketafaa03c5b54fb7a88138
import SprintPacket30d370bc3c1d526ef588
import SprintPacketdf839500c69f023de856
import SprintPacketa6fd6092390ab32ffbae
import SprintPacket4295354d8f015f8a0256
import SprintPacket50568bd33771cbbf7cee
import SprintPacket6d48383b40758e32c878
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintNode_18_0
private theorem validSprintPackete4b0a54561782f4e7d24 : SprintPackete4b0a54561782f4e7d24.slices.all correct=true :=
  direct SprintPackete4b0a54561782f4e7d24.checked
theorem from0 : rangeOK (child [18, 0]) 0 1=true :=
  Sprint.Cert.select validSprintPackete4b0a54561782f4e7d24 0 (x:=⟨[18, 0], 0, 1⟩) rfl
private theorem validSprintPacketa190eb88312e2babd748 : SprintPacketa190eb88312e2babd748.slices.all correct=true :=
  direct SprintPacketa190eb88312e2babd748.checked
theorem from1 : rangeOK (child [18, 0]) 1 2=true :=
  Sprint.Cert.select validSprintPacketa190eb88312e2babd748 0 (x:=⟨[18, 0], 1, 2⟩) rfl
private theorem validSprintPacketccf2e271bafb944d8171 : SprintPacketccf2e271bafb944d8171.slices.all correct=true :=
  direct SprintPacketccf2e271bafb944d8171.checked
theorem from3 : rangeOK (child [18, 0]) 3 4=true :=
  Sprint.Cert.select validSprintPacketccf2e271bafb944d8171 0 (x:=⟨[18, 0], 3, 4⟩) rfl
private theorem validSprintPacketafaa03c5b54fb7a88138 : SprintPacketafaa03c5b54fb7a88138.slices.all correct=true :=
  direct SprintPacketafaa03c5b54fb7a88138.checked
theorem from7 : rangeOK (child [18, 0]) 7 1=true :=
  Sprint.Cert.select validSprintPacketafaa03c5b54fb7a88138 0 (x:=⟨[18, 0], 7, 1⟩) rfl
private theorem validSprintPacket30d370bc3c1d526ef588 : SprintPacket30d370bc3c1d526ef588.slices.all correct=true :=
  direct SprintPacket30d370bc3c1d526ef588.checked
theorem from8 : rangeOK (child [18, 0]) 8 1=true :=
  Sprint.Cert.select validSprintPacket30d370bc3c1d526ef588 0 (x:=⟨[18, 0], 8, 1⟩) rfl
private theorem validSprintPacketdf839500c69f023de856 : SprintPacketdf839500c69f023de856.slices.all correct=true :=
  direct SprintPacketdf839500c69f023de856.checked
theorem from9 : rangeOK (child [18, 0]) 9 1=true :=
  Sprint.Cert.select validSprintPacketdf839500c69f023de856 0 (x:=⟨[18, 0], 9, 1⟩) rfl
private theorem validSprintPacketa6fd6092390ab32ffbae : SprintPacketa6fd6092390ab32ffbae.slices.all correct=true :=
  direct SprintPacketa6fd6092390ab32ffbae.checked
theorem from10 : rangeOK (child [18, 0]) 10 3=true :=
  Sprint.Cert.select validSprintPacketa6fd6092390ab32ffbae 0 (x:=⟨[18, 0], 10, 3⟩) rfl
private theorem validSprintPacket4295354d8f015f8a0256 : SprintPacket4295354d8f015f8a0256.slices.all correct=true :=
  direct SprintPacket4295354d8f015f8a0256.checked
theorem from13 : rangeOK (child [18, 0]) 13 1=true :=
  Sprint.Cert.select validSprintPacket4295354d8f015f8a0256 0 (x:=⟨[18, 0], 13, 1⟩) rfl
private theorem validSprintPacket50568bd33771cbbf7cee : SprintPacket50568bd33771cbbf7cee.slices.all correct=true :=
  direct SprintPacket50568bd33771cbbf7cee.checked
theorem from14 : rangeOK (child [18, 0]) 14 4=true :=
  Sprint.Cert.select validSprintPacket50568bd33771cbbf7cee 0 (x:=⟨[18, 0], 14, 4⟩) rfl
private theorem validSprintPacket6d48383b40758e32c878 : SprintPacket6d48383b40758e32c878.slices.all correct=true :=
  direct SprintPacket6d48383b40758e32c878.checked
theorem from18 : rangeOK (child [18, 0]) 18 10=true :=
  Sprint.Cert.select validSprintPacket6d48383b40758e32c878 0 (x:=⟨[18, 0], 18, 10⟩) rfl
theorem join0_3 : rangeOK (child [18, 0]) 0 3=true :=
  rangeJoin (f:=child [18, 0]) (base:=0) (i:=1) (j:=2) from0 from1
theorem join3_5 : rangeOK (child [18, 0]) 3 5=true :=
  rangeJoin (f:=child [18, 0]) (base:=3) (i:=4) (j:=1) from3 from7
theorem join8_2 : rangeOK (child [18, 0]) 8 2=true :=
  rangeJoin (f:=child [18, 0]) (base:=8) (i:=1) (j:=1) from8 from9
theorem join10_4 : rangeOK (child [18, 0]) 10 4=true :=
  rangeJoin (f:=child [18, 0]) (base:=10) (i:=3) (j:=1) from10 from13
theorem join14_14 : rangeOK (child [18, 0]) 14 14=true :=
  rangeJoin (f:=child [18, 0]) (base:=14) (i:=4) (j:=10) from14 from18
theorem join0_8 : rangeOK (child [18, 0]) 0 8=true :=
  rangeJoin (f:=child [18, 0]) (base:=0) (i:=3) (j:=5) join0_3 join3_5
theorem join8_6 : rangeOK (child [18, 0]) 8 6=true :=
  rangeJoin (f:=child [18, 0]) (base:=8) (i:=2) (j:=4) join8_2 join10_4
theorem join0_14 : rangeOK (child [18, 0]) 0 14=true :=
  rangeJoin (f:=child [18, 0]) (base:=0) (i:=8) (j:=6) join0_8 join8_6
theorem join0_28 : rangeOK (child [18, 0]) 0 28=true :=
  rangeJoin (f:=child [18, 0]) (base:=0) (i:=14) (j:=14) join0_14 join14_14
theorem arity : Sprint.Cert.size [18, 0]=some 28 := by native_decide
theorem checked : Split.good 18 [0]=true :=
  assemble (n:=28) arity join0_28
#check checked
#print axioms checked
end SprintNode_18_0
