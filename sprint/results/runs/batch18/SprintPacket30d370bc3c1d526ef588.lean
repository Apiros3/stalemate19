import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket30d370bc3c1d526ef588
def slices : List Slice := [
  ⟨[18, 0], 8, 1⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket30d370bc3c1d526ef588
