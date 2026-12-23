import RushPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketc65d877f48a7e6244867
def slices : List Slice := [
  ⟨[18, 2], 0, 2⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketc65d877f48a7e6244867
