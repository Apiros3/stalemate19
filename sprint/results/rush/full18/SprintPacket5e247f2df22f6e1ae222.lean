import RushPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket5e247f2df22f6e1ae222
def slices : List Slice := [
  ⟨[18, 0], 0, 2⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket5e247f2df22f6e1ae222
