import SprintAssembly
import SprintPacket91492b8d13bce40ad13a
import SprintPacket7f147cc5354d10595f6f
import SprintPacketc36a55c8a6b1d4b3bae3
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintNode_18_10
private theorem validSprintPacket91492b8d13bce40ad13a : SprintPacket91492b8d13bce40ad13a.slices.all correct=true :=
  direct SprintPacket91492b8d13bce40ad13a.checked
theorem from0 : rangeOK (child [18, 10]) 0 7=true :=
  Sprint.Cert.select validSprintPacket91492b8d13bce40ad13a 1 (x:=⟨[18, 10], 0, 7⟩) rfl
private theorem validSprintPacket7f147cc5354d10595f6f : SprintPacket7f147cc5354d10595f6f.slices.all correct=true :=
  direct SprintPacket7f147cc5354d10595f6f.checked
theorem from7 : rangeOK (child [18, 10]) 7 6=true :=
  Sprint.Cert.select validSprintPacket7f147cc5354d10595f6f 0 (x:=⟨[18, 10], 7, 6⟩) rfl
private theorem validSprintPacketc36a55c8a6b1d4b3bae3 : SprintPacketc36a55c8a6b1d4b3bae3.slices.all correct=true :=
  direct SprintPacketc36a55c8a6b1d4b3bae3.checked
theorem from13 : rangeOK (child [18, 10]) 13 14=true :=
  Sprint.Cert.select validSprintPacketc36a55c8a6b1d4b3bae3 0 (x:=⟨[18, 10], 13, 14⟩) rfl
theorem join0_13 : rangeOK (child [18, 10]) 0 13=true :=
  rangeJoin (f:=child [18, 10]) (base:=0) (i:=7) (j:=6) from0 from7
theorem join0_27 : rangeOK (child [18, 10]) 0 27=true :=
  rangeJoin (f:=child [18, 10]) (base:=0) (i:=13) (j:=14) join0_13 from13
theorem arity : Sprint.Cert.size [18, 10]=some 27 := by native_decide
theorem checked : Split.good 18 [10]=true :=
  assemble (n:=27) arity join0_27
#check checked
#print axioms checked
end SprintNode_18_10
