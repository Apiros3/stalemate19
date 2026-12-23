import RushPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketaf338ffbebfd5350056b
def slices : List Slice := [
  ⟨[18, 0], 8, 3⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketaf338ffbebfd5350056b
