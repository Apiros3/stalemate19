import SprintAssembly
import ArchiveResult
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPilot2
def slices : List Slice := [
  ⟨[2, 0, 0, 5, 0, 0, 8, 1], 1, 1⟩,
  ⟨[2, 1, 0, 9, 2, 1, 0, 3], 0, 1⟩,
  ⟨[2, 0, 1, 2, 2, 2, 0, 2], 1, 1⟩,
  ⟨[2, 1, 0, 5, 9, 2, 0, 1], 1, 1⟩,
  ⟨[2, 1, 1, 0, 0, 1, 0, 0], 1, 1⟩,
  ⟨[2, 1, 4, 0, 6, 1, 3, 0], 1, 1⟩,
  ⟨[2, 0, 6, 4, 1, 1, 0, 1], 1, 1⟩,
  ⟨[2, 1, 4, 9, 2, 1, 1, 1], 1, 1⟩,
  ⟨[2, 1, 2, 1, 0, 1, 1, 1], 0, 1⟩,
  ⟨[2, 1, 6, 0, 1, 0, 0, 0], 1, 1⟩,
  ⟨[2, 0, 0, 5, 5, 0, 0, 1], 1, 1⟩,
  ⟨[2, 0, 0, 0, 9, 0, 0, 0], 1, 1⟩,
  ⟨[2, 1, 4, 6, 0, 0, 2, 3], 1, 1⟩,
  ⟨[2, 0, 9, 1, 0, 0, 0, 0], 1, 1⟩,
  ⟨[2, 1, 6, 2, 0, 3, 0, 0], 0, 1⟩,
  ⟨[2, 1, 0, 8, 1, 1, 0, 1], 1, 1⟩]
theorem computed : packet Replay.odd Replay.even slices=true := by native_decide
theorem checked : slices.all correct=true := reduce_packet Replay.oddReference Replay.evenReference computed
#print axioms checked
end SprintPilot2
