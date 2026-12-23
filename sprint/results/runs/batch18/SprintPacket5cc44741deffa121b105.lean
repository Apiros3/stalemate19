import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket5cc44741deffa121b105
def slices : List Slice := [
  ⟨[18, 2], 14, 4⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket5cc44741deffa121b105
