import RushPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket083458c650fba32d0222
def slices : List Slice := [
  ⟨[18, 2], 2, 5⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket083458c650fba32d0222
