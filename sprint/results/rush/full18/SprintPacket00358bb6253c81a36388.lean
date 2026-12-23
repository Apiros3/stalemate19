import RushPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket00358bb6253c81a36388
def slices : List Slice := [
  ⟨[18, 3], 7, 15⟩,
  ⟨[18, 3], 22, 5⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket00358bb6253c81a36388
