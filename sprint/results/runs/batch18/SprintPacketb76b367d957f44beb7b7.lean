import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketb76b367d957f44beb7b7
def slices : List Slice := [
  ⟨[18, 9], 7, 7⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketb76b367d957f44beb7b7
