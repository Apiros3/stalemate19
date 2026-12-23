import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket11457c68255187f5f5df
def slices : List Slice := [
  ⟨[18], 15, 2⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket11457c68255187f5f5df
