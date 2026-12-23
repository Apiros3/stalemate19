import ScanSplit
open Chess Chess.Generator Chess.Generator.Scan Chess.Generator.Scan.Split

def main (args : List String) : IO Unit := do
  let msg := "Expected list, all, show BATCH [CHILD ...], or check BATCH [CHILD ...]"
  match args with
  | ["list"] =>
    for (supp,d) in batches, i in [:batches.length] do
      IO.println s!"{i} supplemental={supp} pawn_budget={d}"
  | ["all"] =>
    unless Joint.checkTogether (verify 17) (verify 18) do throw (IO.userError "Check failed")
    IO.println "Full computation returned true"
  | cmd::batch::rest =>
    let some b := batch.toNat? | throw (IO.userError msg)
    let some path := rest.mapM String.toNat? | throw (IO.userError msg)
    let some w := select b path | throw (IO.userError "Invalid path")
    if cmd=="show" then
      IO.println s!"slots={w.done} remaining={w.state.rem} pawns_left={w.todo.length}"
      if w.todo.isEmpty then
        IO.println "Leaf"
      else
        let cs := children w
        for z in cs, i in [:cs.length] do
          IO.println s!"{i} slots={z.done} remaining={z.state.rem}"
    else if cmd=="check" then
      let start ← IO.monoMsNow
      unless good b path do throw (IO.userError "Check failed")
      IO.println s!"Passed batch={b} path={path} in {(← IO.monoMsNow)-start} ms"
    else throw (IO.userError msg)
  | _ => throw (IO.userError msg)
