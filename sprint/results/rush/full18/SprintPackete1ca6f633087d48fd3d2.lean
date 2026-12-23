import RushPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPackete1ca6f633087d48fd3d2
def slices : List Slice := [
  ⟨[18], 11, 2⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPackete1ca6f633087d48fd3d2
