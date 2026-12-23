import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket76984668113b77116010
def slices : List Slice := [
  ⟨[18, 5], 12, 15⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket76984668113b77116010
