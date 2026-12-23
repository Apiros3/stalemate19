import Replay
import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket5e7999994785a64ef756
def slices : List Slice := [
  ⟨[11, 1, 0, 6, 0, 2, 2, 1], 0, 2⟩]
theorem checked : packet Replay.odd Replay.even slices=true := by native_decide
#print axioms checked
end SprintPacket5e7999994785a64ef756
