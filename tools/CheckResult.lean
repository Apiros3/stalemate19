import SprintForest
import Lean.Util.CollectAxioms

#check SprintForest.checked
example : Chess.LeastStalemate 19 := SprintForest.checked
#print axioms SprintForest.checked

run_cmd do
  let allowed := [``propext, ``Quot.sound, ``Lean.ofReduceBool]
  for ax in ← Lean.collectAxioms ``SprintForest.checked do
    unless allowed.contains ax do
      throwError "Unexpected axiom in the final theorem: {ax}"
