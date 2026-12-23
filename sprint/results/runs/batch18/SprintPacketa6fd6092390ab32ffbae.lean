import SprintPlugin
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
namespace SprintPacketa6fd6092390ab32ffbae
def slices : List Slice := [
  ⟨[18, 0], 10, 3⟩]
theorem checked : packet [] [] slices=true := by native_decide
#print axioms checked
end SprintPacketa6fd6092390ab32ffbae
