import RushPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket96dee4027b5f1f205a12
def slices : List Slice := [
  ⟨[18, 3], 0, 7⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket96dee4027b5f1f205a12
