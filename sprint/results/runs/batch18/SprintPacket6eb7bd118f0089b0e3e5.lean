import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket6eb7bd118f0089b0e3e5
def slices : List Slice := [
  ⟨[18, 2], 1, 2⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket6eb7bd118f0089b0e3e5
