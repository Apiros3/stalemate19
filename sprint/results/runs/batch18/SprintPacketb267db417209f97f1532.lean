import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketb267db417209f97f1532
def slices : List Slice := [
  ⟨[18, 8], 13, 14⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketb267db417209f97f1532
