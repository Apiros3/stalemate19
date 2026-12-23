import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket97eb5cd2d875c5637a16
def slices : List Slice := [
  ⟨[18, 2], 18, 10⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket97eb5cd2d875c5637a16
