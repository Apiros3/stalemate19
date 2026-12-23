import RushPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket05e9849c62e9f071b4bd
def slices : List Slice := [
  ⟨[18], 14, 3⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket05e9849c62e9f071b4bd
