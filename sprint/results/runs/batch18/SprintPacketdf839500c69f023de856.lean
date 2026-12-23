import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketdf839500c69f023de856
def slices : List Slice := [
  ⟨[18, 0], 9, 1⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketdf839500c69f023de856
