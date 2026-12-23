import SprintAssembly
import SprintPacket26bfcf9fe91360019b5c
import SprintPacketfb92808ca18838768ea2
import SprintPacket80b6e6f9e584860533ba
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintNode_18_13
private theorem validSprintPacket26bfcf9fe91360019b5c : SprintPacket26bfcf9fe91360019b5c.slices.all correct=true :=
  direct SprintPacket26bfcf9fe91360019b5c.checked
theorem from0 : rangeOK (child [18, 13]) 0 7=true :=
  Sprint.Cert.select validSprintPacket26bfcf9fe91360019b5c 0 (x:=⟨[18, 13], 0, 7⟩) rfl
private theorem validSprintPacketfb92808ca18838768ea2 : SprintPacketfb92808ca18838768ea2.slices.all correct=true :=
  direct SprintPacketfb92808ca18838768ea2.checked
theorem from7 : rangeOK (child [18, 13]) 7 6=true :=
  Sprint.Cert.select validSprintPacketfb92808ca18838768ea2 0 (x:=⟨[18, 13], 7, 6⟩) rfl
private theorem validSprintPacket80b6e6f9e584860533ba : SprintPacket80b6e6f9e584860533ba.slices.all correct=true :=
  direct SprintPacket80b6e6f9e584860533ba.checked
theorem from13 : rangeOK (child [18, 13]) 13 14=true :=
  Sprint.Cert.select validSprintPacket80b6e6f9e584860533ba 0 (x:=⟨[18, 13], 13, 14⟩) rfl
theorem join0_13 : rangeOK (child [18, 13]) 0 13=true :=
  rangeJoin (f:=child [18, 13]) (base:=0) (i:=7) (j:=6) from0 from7
theorem join0_27 : rangeOK (child [18, 13]) 0 27=true :=
  rangeJoin (f:=child [18, 13]) (base:=0) (i:=13) (j:=14) join0_13 from13
theorem arity : Sprint.Cert.size [18, 13]=some 27 := by native_decide
theorem checked : Split.good 18 [13]=true :=
  assemble (n:=27) arity join0_27
#check checked
#print axioms checked
end SprintNode_18_13
