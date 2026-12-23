import RushPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket2fd48510a6d26be06cda
def slices : List Slice := [
  ⟨[18, 4], 0, 6⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket2fd48510a6d26be06cda
