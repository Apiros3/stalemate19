import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketccf2e271bafb944d8171
def slices : List Slice := [
  ⟨[18, 0], 3, 4⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketccf2e271bafb944d8171
