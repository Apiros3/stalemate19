import Lean.Elab.Tactic.Omega.Frontend

open Lean Meta Elab Tactic

/-- Run the arithmetic solver and insist on finding genuine decision
procedures for the classical placeholders in its propositional steps.
The resulting proof is checked by Lean's kernel in the usual way. -/
elab "arith" : tactic => do
  let name ← Term.getDeclName?
  liftMetaFinishingTactic fun goal => do
    let some target ← goal.falseOrByContra (some false) | return ()
    target.withContext do
      let goalType ← target.getType
      let candidate ← mkFreshExprSyntheticOpaqueMVar goalType
      Omega.omega (← getLocalHyps).toList candidate.mvarId!
      let proof ← instantiateMVars candidate
      let proof ← Meta.transform proof (pre := fun e => do
        if e.isAppOfArity ``Classical.propDecidable 1 then
          return .done (← synthInstance (mkApp (mkConst ``Decidable) e.appArg!))
        return .continue)
      target.assign (← mkAuxTheorem (prefix? := name) goalType proof (zetaDelta := true))
