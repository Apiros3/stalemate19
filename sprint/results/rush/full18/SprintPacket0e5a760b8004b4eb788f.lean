import RushPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket0e5a760b8004b4eb788f
def slices : List Slice := [
  ⟨[18, 8], 14, 13⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket0e5a760b8004b4eb788f
