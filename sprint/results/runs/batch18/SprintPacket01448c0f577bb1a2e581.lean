import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket01448c0f577bb1a2e581
def slices : List Slice := [
  ⟨[18, 4], 0, 2⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket01448c0f577bb1a2e581
