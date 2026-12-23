import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket50568bd33771cbbf7cee
def slices : List Slice := [
  ⟨[18, 0], 14, 4⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket50568bd33771cbbf7cee
