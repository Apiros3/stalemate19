import RushPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketd5fd8b3f4ea8f80fdb6e
def slices : List Slice := [
  ⟨[18], 5, 1⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketd5fd8b3f4ea8f80fdb6e
