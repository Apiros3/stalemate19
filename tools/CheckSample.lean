import SprintForest
import Lean.Util.CollectAxioms

/- Both smoke-test trees cover the same small subtree. Check the type and
   dependencies of the result with and without archive membership. -/
example : Chess.Generator.Scan.Split.good 11 [1, 0, 6, 0, 2, 2, 1] = true :=
  SprintForest.checked

#print axioms SprintForest.checked

run_cmd do
  for ax in ← Lean.collectAxioms ``SprintForest.checked do
    unless [``propext, ``Quot.sound, ``Lean.ofReduceBool].contains ax do
      throwError "Unexpected axiom in the sample theorem: {ax}"
