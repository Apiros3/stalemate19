import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketcbfb7ca2043d9dbb19c9
def slices : List Slice := [
  ⟨[18, 2], 7, 1⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketcbfb7ca2043d9dbb19c9
