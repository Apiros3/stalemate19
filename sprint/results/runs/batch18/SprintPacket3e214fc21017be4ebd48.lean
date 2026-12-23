import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket3e214fc21017be4ebd48
def slices : List Slice := [
  ⟨[18, 3], 3, 3⟩,
  ⟨[18, 3], 6, 1⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket3e214fc21017be4ebd48
