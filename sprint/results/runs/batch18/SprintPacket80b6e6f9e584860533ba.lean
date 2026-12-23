import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket80b6e6f9e584860533ba
def slices : List Slice := [
  ⟨[18, 13], 13, 14⟩,
  ⟨[18], 14, 1⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket80b6e6f9e584860533ba
