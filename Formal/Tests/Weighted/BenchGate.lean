import SeedGate
open Chess Chess.Generator Chess.Generator.Scan Chess.Ledger
def main : IO Unit := do
  let slots : List Int := [8,9,10,11,12,13,14,15]
  let t ← IO.monoMsNow
  let mut ok := 0
  for k in squares do
    let b := Seed.mk (false,0) slots none k []
    if Gate.common b then ok := ok+1
  IO.println s!"{ok} of 64 king prechecks accepted in {(← IO.monoMsNow)-t}ms"
