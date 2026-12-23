import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket309685f5a8309e4a92c3
def slices : List Slice := [
  ⟨[18, 3], 7, 5⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket309685f5a8309e4a92c3
