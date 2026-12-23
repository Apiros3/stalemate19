import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket7cf8ca7a58dacb41e1f8
def slices : List Slice := [
  ⟨[18, 2], 0, 1⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket7cf8ca7a58dacb41e1f8
