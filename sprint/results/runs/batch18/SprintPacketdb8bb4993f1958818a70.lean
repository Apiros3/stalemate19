import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketdb8bb4993f1958818a70
def slices : List Slice := [
  ⟨[18, 2], 10, 3⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketdb8bb4993f1958818a70
