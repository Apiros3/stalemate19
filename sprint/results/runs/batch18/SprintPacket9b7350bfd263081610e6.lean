import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket9b7350bfd263081610e6
def slices : List Slice := [
  ⟨[18, 3], 12, 8⟩,
  ⟨[18, 3], 20, 7⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket9b7350bfd263081610e6
