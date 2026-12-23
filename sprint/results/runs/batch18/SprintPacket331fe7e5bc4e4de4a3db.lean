import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket331fe7e5bc4e4de4a3db
def slices : List Slice := [
  ⟨[18, 2], 3, 4⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket331fe7e5bc4e4de4a3db
