import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacket7f147cc5354d10595f6f
def slices : List Slice := [
  ⟨[18, 10], 7, 6⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacket7f147cc5354d10595f6f
