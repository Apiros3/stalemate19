import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketb6020e09c9f38acdf063
def slices : List Slice := [
  ⟨[18, 5], 0, 6⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketb6020e09c9f38acdf063
