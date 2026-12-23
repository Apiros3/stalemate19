import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket81c8c9d2418a57f4e539
def slices : List Slice := [
  ⟨[18, 8], 8, 5⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket81c8c9d2418a57f4e539
