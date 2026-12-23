import SprintAssembly
import SprintPacket01448c0f577bb1a2e581
import SprintPacket5e866f00ee09c400be14
import SprintPacketa243ad11909ba1e26553
import SprintPacket8e246c49531a9d01b3c3
import SprintPacketf01e37c825a1df8315d3
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintNode_18_4
private theorem validSprintPacket01448c0f577bb1a2e581 : SprintPacket01448c0f577bb1a2e581.slices.all correct=true :=
  direct SprintPacket01448c0f577bb1a2e581.checked
theorem from0 : rangeOK (child [18, 4]) 0 2=true :=
  Sprint.Cert.select validSprintPacket01448c0f577bb1a2e581 0 (x:=⟨[18, 4], 0, 2⟩) rfl
private theorem validSprintPacket5e866f00ee09c400be14 : SprintPacket5e866f00ee09c400be14.slices.all correct=true :=
  direct SprintPacket5e866f00ee09c400be14.checked
theorem from2 : rangeOK (child [18, 4]) 2 4=true :=
  Sprint.Cert.select validSprintPacket5e866f00ee09c400be14 0 (x:=⟨[18, 4], 2, 4⟩) rfl
private theorem validSprintPacketa243ad11909ba1e26553 : SprintPacketa243ad11909ba1e26553.slices.all correct=true :=
  direct SprintPacketa243ad11909ba1e26553.checked
theorem from6 : rangeOK (child [18, 4]) 6 1=true :=
  Sprint.Cert.select validSprintPacketa243ad11909ba1e26553 0 (x:=⟨[18, 4], 6, 1⟩) rfl
private theorem validSprintPacket8e246c49531a9d01b3c3 : SprintPacket8e246c49531a9d01b3c3.slices.all correct=true :=
  direct SprintPacket8e246c49531a9d01b3c3.checked
theorem from7 : rangeOK (child [18, 4]) 7 5=true :=
  Sprint.Cert.select validSprintPacket8e246c49531a9d01b3c3 0 (x:=⟨[18, 4], 7, 5⟩) rfl
private theorem validSprintPacketf01e37c825a1df8315d3 : SprintPacketf01e37c825a1df8315d3.slices.all correct=true :=
  direct SprintPacketf01e37c825a1df8315d3.checked
theorem from12 : rangeOK (child [18, 4]) 12 9=true :=
  Sprint.Cert.select validSprintPacketf01e37c825a1df8315d3 0 (x:=⟨[18, 4], 12, 9⟩) rfl
theorem from21 : rangeOK (child [18, 4]) 21 6=true :=
  Sprint.Cert.select validSprintPacketf01e37c825a1df8315d3 1 (x:=⟨[18, 4], 21, 6⟩) rfl
theorem join0_6 : rangeOK (child [18, 4]) 0 6=true :=
  rangeJoin (f:=child [18, 4]) (base:=0) (i:=2) (j:=4) from0 from2
theorem join6_6 : rangeOK (child [18, 4]) 6 6=true :=
  rangeJoin (f:=child [18, 4]) (base:=6) (i:=1) (j:=5) from6 from7
theorem join12_15 : rangeOK (child [18, 4]) 12 15=true :=
  rangeJoin (f:=child [18, 4]) (base:=12) (i:=9) (j:=6) from12 from21
theorem join0_12 : rangeOK (child [18, 4]) 0 12=true :=
  rangeJoin (f:=child [18, 4]) (base:=0) (i:=6) (j:=6) join0_6 join6_6
theorem join0_27 : rangeOK (child [18, 4]) 0 27=true :=
  rangeJoin (f:=child [18, 4]) (base:=0) (i:=12) (j:=15) join0_12 join12_15
theorem arity : Sprint.Cert.size [18, 4]=some 27 := by native_decide
theorem checked : Split.good 18 [4]=true :=
  assemble (n:=27) arity join0_27
#check checked
#print axioms checked
end SprintNode_18_4
