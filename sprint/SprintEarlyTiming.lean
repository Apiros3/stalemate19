import SprintEngine

open Chess Chess.Generator Chess.Generator.Scan Chess.Generator.Scan.Rapid

@[extern "sample_time"] opaque cpu : Bool → IO UInt64

-- Clock production enumeration with a callback that does no officer search.
-- The main sample also times promotion expansion, so the sum errs high there.
@[noinline] def early (sh : Bool × Nat) (rows : List (List Int)) :=
  rows.all (sprintAll (fun _ _ => true) sh)

def main (args : List String) : IO Unit := do
  let input ← IO.FS.readFile args[0]!
  let rows := (input.trim.splitOn "\n").map fun s => (s.splitOn " ").map String.toInt!
  let out ← IO.getStdout
  out.putStrLn "batch,vectors,ns,ok"
  for arg in args.tail do
    let batch := arg.toNat!
    let sh := batches[batch%19]!
    let maximum := if batch%19 ≤ 3 then 64 else if batch%19 ≤ 5 then 256 else 2048
    let rs := ((rows.filter fun row => row.head! == (batch:Int)).map List.tail).take maximum
    if !rs.isEmpty then
      let t ← cpu true
      let ok := early sh rs
      let u ← cpu ok
      if !ok then throw (IO.userError "unexpected rejection")
      out.putStrLn s!"{batch},{rs.length},{u-t},{ok}"
      out.flush
