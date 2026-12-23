import RushPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketf26b8a1ec05f3ea8d397
def slices : List Slice := [
  ⟨[18], 10, 1⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketf26b8a1ec05f3ea8d397
