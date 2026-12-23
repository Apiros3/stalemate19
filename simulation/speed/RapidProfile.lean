import RapidTight
import SpeedCalls
open Chess Chess.Generator Chess.Generator.Scan Chess.Kind Chess.Cpp Chess.Ledger
open Chess.Endpoint Chess.Reconstruct Chess.Generator.Cpp Chess.Generator.Scan.Rapid
@[noinline] def seed (_ : Seed) (_ : Run) := true

@[noinline] def bench (level : Nat) (sh : Bool × Nat) (rows : List (List Int)) : Nat := Id.run do
  let mut c := 0
  for slots in rows do
    if level=4 then
      c := c+(runAll seed sh slots).toNat
      continue
    for cs in modes do
      for k in kingSquares sh.2 slots cs do
        let b := Seed.mk sh slots cs k []
        let y := prepare b
        if level=0 then
          c := c + (common y).toNat
        else if level=1 then c := c + (runKing seed sh slots cs k).toNat
        else if level=2 then
          if common y then
            for z in catalog cs k do
              if localCuts y z then
                if y.plain then
                  if finalCuts y z then c := c+1
                else c := c+1
        else if level=3 then
          if common y && !y.plain then
            for z in catalog cs k do
              if localCuts y z then
                let r := { b with act := z.act }
                c := c + (promotedRuns r r.run).length
  return c

def main (args : List String) : IO Unit := do
  let level := args[0]!.toNat!
  let maxRows := args[1]!.toNat!
  let minBatch := args[2]!.toNat!
  let maxBatch := args[3]!.toNat!
  let input ← IO.FS.readFile "../../value/census/sample.txt"
  let rows := (input.trim.splitOn "\n").map fun s => (s.splitOn " ").map String.toInt!
  let out ← IO.getStdout
  out.putStrLn "level,batch,vectors,count,ns"
  let warm := bench 1 batches[0]! [List.replicate 8 (-1)]
  if warm=0 then throw (IO.userError "warm")
  for batch in [minBatch:maxBatch+1] do
    let sh := batches[batch]!
    let sample := ((rows.filter fun row => row.head! == (batch:Int)).map List.tail).take maxRows
    let t ← IO.monoNanosNow
    let c := bench level sh sample
    let u ← IO.monoNanosNow
    out.putStrLn s!"{level},{batch},{sample.length},{c},{u-t}"
    out.flush
