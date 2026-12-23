import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketad4f1e0ba7ea9af49108
def slices : List Slice := [
  ⟨[18, 8], 2, 5⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketad4f1e0ba7ea9af49108
