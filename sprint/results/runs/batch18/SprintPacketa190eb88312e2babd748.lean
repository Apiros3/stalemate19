import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketa190eb88312e2babd748
def slices : List Slice := [
  ⟨[18, 0], 1, 2⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketa190eb88312e2babd748
