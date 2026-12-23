import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPackete4b0a54561782f4e7d24
def slices : List Slice := [
  ⟨[18, 0], 0, 1⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPackete4b0a54561782f4e7d24
