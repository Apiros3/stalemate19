import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket73f8e914d8c4b4f69c8f
def slices : List Slice := [
  ⟨[18, 2], 9, 1⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket73f8e914d8c4b4f69c8f
