import RushAssembly
import SprintPacketc72161eb1d33b6573ac2
import SprintPacketc69b727dbc95ca9e67f4
import SprintPacket0e5a760b8004b4eb788f
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintNode_18_8
private theorem validSprintPacketc72161eb1d33b6573ac2 : SprintPacketc72161eb1d33b6573ac2.slices.all correct=true :=
  direct SprintPacketc72161eb1d33b6573ac2.checked
theorem from0 : rangeOK (child [18, 8]) 0 7=true :=
  Sprint.Cert.select validSprintPacketc72161eb1d33b6573ac2 0 (x:=⟨[18, 8], 0, 7⟩) rfl
private theorem validSprintPacketc69b727dbc95ca9e67f4 : SprintPacketc69b727dbc95ca9e67f4.slices.all correct=true :=
  direct SprintPacketc69b727dbc95ca9e67f4.checked
theorem from7 : rangeOK (child [18, 8]) 7 7=true :=
  Sprint.Cert.select validSprintPacketc69b727dbc95ca9e67f4 0 (x:=⟨[18, 8], 7, 7⟩) rfl
private theorem validSprintPacket0e5a760b8004b4eb788f : SprintPacket0e5a760b8004b4eb788f.slices.all correct=true :=
  direct SprintPacket0e5a760b8004b4eb788f.checked
theorem from14 : rangeOK (child [18, 8]) 14 13=true :=
  Sprint.Cert.select validSprintPacket0e5a760b8004b4eb788f 0 (x:=⟨[18, 8], 14, 13⟩) rfl
theorem join0_14 : rangeOK (child [18, 8]) 0 14=true :=
  rangeJoin (f:=child [18, 8]) (base:=0) (i:=7) (j:=7) from0 from7
theorem join0_27 : rangeOK (child [18, 8]) 0 27=true :=
  rangeJoin (f:=child [18, 8]) (base:=0) (i:=14) (j:=13) join0_14 from14
theorem arity : Sprint.Cert.size [18, 8]=some 27 := by native_decide
theorem checked : Split.good 18 [8]=true :=
  assemble (n:=27) arity join0_27
#check checked
#print axioms checked
end SprintNode_18_8
