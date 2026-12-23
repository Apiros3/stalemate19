import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketc36a55c8a6b1d4b3bae3
def slices : List Slice := [
  ⟨[18, 10], 13, 14⟩,
  ⟨[18], 11, 2⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketc36a55c8a6b1d4b3bae3
