import ArchiveResult
import Lean.Util.CollectAxioms

/- Check both transfers before the long coverage computation. The two
   minimum theorems here still have an explicit coverage hypothesis. -/
run_cmd do
  for decl in [``Replay.oddReference, ``Replay.evenReference,
      ``Replay.oddRestart, ``Replay.evenRestart, ``Replay.referenceCertificate,
      ``Replay.minimum_if_covered, ``Replay.minimum_via_fast] do
    let axioms ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl} uses {axioms}"
    for ax in axioms do
      unless [``propext, ``Quot.sound, ``Lean.ofReduceBool].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
