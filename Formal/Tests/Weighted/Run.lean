import ScanKing
open Chess Chess.Generator Chess.Generator.Scan Chess.Ledger
def main : IO Unit := do
  let slots : List Int := [8,9,10,11,12,13,14,15]
  for k in [(4,0), (2,0), (4,1)] do
    let t ← IO.monoMsNow
    let mut ok := 0
    for a in (Endpos.subsets officers).take 16 do
      let b := Seed.mk (false,0) slots none k a
      if b.cuts then ok := ok+1
    IO.println s!"King {k} {ok} of 16 accepted in {(← IO.monoMsNow)-t}ms"
    (← IO.getStdout).flush
