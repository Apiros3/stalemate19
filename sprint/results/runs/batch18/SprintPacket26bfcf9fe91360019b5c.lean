import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket26bfcf9fe91360019b5c
def slices : List Slice := [
  ⟨[18, 13], 0, 7⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket26bfcf9fe91360019b5c
