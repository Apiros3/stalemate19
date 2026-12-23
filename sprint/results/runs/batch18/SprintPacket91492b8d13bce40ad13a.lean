import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket91492b8d13bce40ad13a
def slices : List Slice := [
  ⟨[18, 9], 14, 13⟩,
  ⟨[18, 10], 0, 7⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket91492b8d13bce40ad13a
