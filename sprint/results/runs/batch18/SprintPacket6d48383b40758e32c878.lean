import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket6d48383b40758e32c878
def slices : List Slice := [
  ⟨[18, 0], 18, 10⟩,
  ⟨[18], 1, 1⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket6d48383b40758e32c878
