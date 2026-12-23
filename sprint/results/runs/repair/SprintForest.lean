import SprintAssembly
import ArchiveResult
import SprintPacket5e7999994785a64ef756
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintForest
private theorem validSprintPacket5e7999994785a64ef756 : SprintPacket5e7999994785a64ef756.slices.all correct=true :=
  reduce_packet Replay.oddReference Replay.evenReference SprintPacket5e7999994785a64ef756.checked
theorem from0 : rangeOK (child [11, 1, 0, 6, 0, 2, 2, 1]) 0 2=true :=
  Sprint.Cert.select validSprintPacket5e7999994785a64ef756 0 (x:=⟨[11, 1, 0, 6, 0, 2, 2, 1], 0, 2⟩) rfl
theorem arity : Sprint.Cert.size [11, 1, 0, 6, 0, 2, 2, 1]=some 2 := by native_decide
theorem checked : Split.good 11 [1, 0, 6, 0, 2, 2, 1]=true :=
  assemble (n:=2) arity from0
#check checked
#print axioms checked
end SprintForest
