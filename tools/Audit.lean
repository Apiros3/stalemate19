import Stalemate
import Stalemate.Certificate.Frontier
import Stalemate.Certificate.Assembly
import Stalemate.Certificate.Transfer.TicketTransfer
import Lean.Util.CollectAxioms

/- Check transitive dependencies. A proof that merely avoids mentioning choice
   locally can still depend on it through a lemma or a tactic. -/
run_cmd do
  unless (← Lean.collectAxioms ``Chess.upper).isEmpty do
    throwError "The 19-ply witness must remain axiom-free"
  let finite := #[``Chess.upper, ``Chess.start_iff, ``Chess.decidePossibleAt,
    ``Chess.decideLeastStalemate, ``Chess.exact_reduction, ``Chess.verified_bounds,
    ``Chess.no_nine, ``Chess.mirror_play, ``Chess.mirror_stale, ``Chess.normalized_iff,
    ``Chess.four_lengths, ``Chess.window_normalized, ``Chess.Endpoint.Terminal.king_coverage,
    ``Chess.Endpoint.Terminal.king_defender, ``Chess.Endpoint.Terminal.capture_pin,
    ``Chess.Endpoint.Terminal.push_pin, ``BitSearch.Memo.Same.answer,
    ``BitSearch.Fast.gen_eq, ``BitSearch.Fast.inCheck_eq]
  let general := #[``Chess.Cpp.Deaths.progress, ``Chess.Generator.Cpp.ThroughPlans.funded,
    ``Chess.Generator.Scan.exhaustive_both,
    ``Chess.Generator.Scan.Ticket.reference_archive, ``Chess.Generator.Scan.Sprint.rushWork_eq,
    ``Chess.Generator.Scan.Sprint.Cert.reduce_packet, ``Chess.Generator.Scan.Sprint.Cert.finish]
  for decl in finite ++ general do
    let axioms ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl} uses {axioms}"
    for ax in axioms do
      unless [``propext, ``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"

/- Walk the full import graph, including private lemmas and auxiliary results.
   Share Lean's visited set so that each dependency is inspected just once.
   The tactic implementation is elaborator code. Its generated proof terms
   belong to the modules using it and are checked along with their callers. -/
run_cmd do
  let env ← Lean.getEnv
  let mut seen : Lean.CollectAxioms.State := {}
  let mut checked := 0
  let mut decls := 0
  for (mod, i) in env.header.moduleNames.toList.zipIdx do
    if (`Stalemate).isPrefixOf mod && mod != `Stalemate.Tactic.ConstructiveOmega then
      checked := checked + 1
      for decl in env.header.moduleData[i]!.constNames do
        -- The compiler also puts unsafe code-generation artifacts into
        -- oleans. Only safe declarations can enter a kernel proof.
        let some info := env.find? decl | throwError "Missing declaration {decl}"
        if info.isUnsafe then continue
        decls := decls + 1
        seen := ((Lean.CollectAxioms.collect decl).run env).run seen |>.2
        for ax in seen.axioms do
          unless [``propext, ``Quot.sound].contains ax do
            throwError "{mod} declaration {decl} depends on unexpected axiom {ax}"
  Lean.logInfo m!"Audited {decls} safe declarations in {checked} modules. Axioms used: {seen.axioms}"
