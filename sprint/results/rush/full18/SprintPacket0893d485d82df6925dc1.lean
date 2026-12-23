import RushPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket0893d485d82df6925dc1
def slices : List Slice := [
  ⟨[18, 4], 13, 14⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket0893d485d82df6925dc1
