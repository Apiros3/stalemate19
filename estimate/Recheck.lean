import TicketQuick
import RapidBranch
import RapidTight
import RapidWalk
import ProbeWalkFast
open Chess Chess.Generator Chess.Generator.Scan Chess.Kind Chess.Cpp Chess.Ledger
open Chess.Endpoint Chess.Reconstruct Chess.Generator.Cpp Chess.Generator.Scan.Rapid

def readWindow (s : String) : IO (List Raw) := do
  let x ← IO.FS.readFile s
  if x.isEmpty then return []
  let some rs := Ticket.lines (if x.endsWith "\n" then x.dropRight 1 else x)
    | throw (IO.userError "Invalid archive")
  return rs

structure Selected where
  b : Seed
  y : Run
  d : Nat
  prom : Bool

@[noinline] def sample (sh : Bool × Nat) (rows : List (List Int)) (maxN step : Nat) :
    List Selected × Nat × Nat := Id.run do
  let mut selected := []
  let mut total := 0
  let mut promotion := 0
  for slots in rows do
    let f := fixed sh slots
    for cs in modes do
      for k in kingSquares sh.2 slots cs do
        let y := budget f sh.2 cs k
        if common y && viable y then
          let l := limits y
          for z in (catalog cs k).attach do
            if allows y l z.val then
              total := total+1
              if !y.plain then promotion := promotion+1
              if (total + step/2) % step == 0 && total ≤ maxN*step then
                let b : Seed := ⟨sh,slots,cs,k,z.val.act⟩
                let x := packed b y z.val rfl (inCatalog sh slots z.property)
                selected := ⟨b,x,y.price,!y.plain⟩::selected
  return (selected.reverse,total,promotion)


@[extern "sample_time"] opaque cpu : Bool → IO UInt64

def main (args : List String) : IO Unit := do
  let maxN := args[0]!.toNat!
  let input ← IO.FS.readFile "../value/census/sample.txt"
  let rows := (input.trim.splitOn "\n").map fun s => (s.splitOn " ").map String.toInt!
  let counts ← IO.FS.readFile "../simulation/speed/report2.csv"
  let o0 := Ticket.index (← readWindow "../scale/inputs/full17.txt")
  let e0 := Ticket.index (← readWindow "../scale/inputs/full18.txt")
  let o := fun r => o0 r || Ticket.Quick.run .reference 17 r
  let e := fun r => e0 r || Ticket.Quick.run .reference 18 r
  let out ← IO.getStdout
  out.putStrLn "batch,count,number,ns,ok"
  for arg in args.tail do
    let batch := arg.toNat!
    let sh := batches[batch]!
    let n := (((counts.splitOn "\n")[batch+1]!).splitOn ",")[3]!.toNat!
    let rows := ((rows.filter fun row => row.head! == (batch:Int)).map List.tail).take 256
    let (selected,found,_) := sample sh rows maxN (max 1 ((n+maxN-1)/maxN))
    if found != n then throw (IO.userError s!"count mismatch {batch} {found} {n}")
    let mut i := 0
    for x in selected do
      i := i+1
      let t ← cpu true
      let entries := if x.prom then promotedRuns x.b x.y else [x.y]
      let ok := entries.all (runChecks o e x.b)
      let u ← cpu ok
      out.putStrLn s!"{batch},{found},{i},{u-t},{ok}"
      if !ok then throw (IO.userError "coverage failure")
      if i%100=0 then out.flush
    out.flush
