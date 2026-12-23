import RushPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketc72161eb1d33b6573ac2
def slices : List Slice := [
  ⟨[18, 8], 0, 7⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketc72161eb1d33b6573ac2
