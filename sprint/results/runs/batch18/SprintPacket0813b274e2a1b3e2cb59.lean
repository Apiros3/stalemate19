import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket0813b274e2a1b3e2cb59
def slices : List Slice := [
  ⟨[18], 19, 4⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket0813b274e2a1b3e2cb59
