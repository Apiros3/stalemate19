import RushPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket76452a21aea931702e24
def slices : List Slice := [
  ⟨[18, 2], 8, 3⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket76452a21aea931702e24
