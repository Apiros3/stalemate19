import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPackete14fd3d50d981e5128af
def slices : List Slice := [
  ⟨[18, 2], 13, 1⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPackete14fd3d50d981e5128af
