import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketf01e37c825a1df8315d3
def slices : List Slice := [
  ⟨[18, 4], 12, 9⟩,
  ⟨[18, 4], 21, 6⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketf01e37c825a1df8315d3
