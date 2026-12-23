import ScanWitness

open Chess Chess.Cpp Chess.Generator.Scan
def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  for line in ← IO.FS.lines (args.headD "controls.txt") do
    let some xs := ((line.splitOn " ").mapM String.toInt?).map List.toArray
      | throw (IO.userError "Expected integers")
    unless xs.size == 25 do throw (IO.userError "Expected 25 fields")
    let start ← IO.monoMsNow
    let row := xs.extract 2 25
    let n := xs[0]!.toNat
    let ok := Witness.reaches n row
    IO.println s!"{n}/{xs[1]!} generated={ok} {(← IO.monoMsNow)-start} ms"
    out.flush
    unless ok do throw (IO.userError "Failed to reconstruct a candidate")
