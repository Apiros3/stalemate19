import RushPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketfd76608a0b02caa868af
def slices : List Slice := [
  ⟨[18], 17, 6⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketfd76608a0b02caa868af
