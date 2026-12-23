import RapidTight
import RapidWalk
import RapidReady
open Chess Chess.Generator Chess.Generator.Scan Chess.Kind Chess.Cpp Chess.Ledger
open Chess.Endpoint Chess.Reconstruct Chess.Generator.Cpp Chess.Generator.Scan.Rapid

structure Stats where
  nodes : Nat := 0
  leaves : Nat := 0
  ends : Nat := 0
  left : Nat := 0
  right : Nat := 0

def tallySurvey (depth : Nat) (cs : Option Bool) (k : Sq) (d : Nat) :
    Nat → Frame → Stats → Stats
  | 0,_,s => s
  | fuel+1,y,s =>
    if s.nodes≥20000 ∨ s.leaves≥32 then s else
    let s := {s with nodes:=s.nodes+1}
    if y.x.s.act=[] ∨ y.x.s.w=0 then
      if y.first=none then
        let s := {s with leaves:=s.leaves+1}
        let x := y.terminal
        let e := endDirect x k
        let s := {s with ends:=s.ends+e.length}
        if depth=1 then s else
        {s with left:=s.left+(ready x 17 cs k d e).length, right:=s.right+(ready x 18 cs k d e).length}
      else s
    else if y.check d then
      (y.branches cs k).foldl (fun v x => tallySurvey depth cs k d fuel x v) s
    else s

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
              if (total + step/2) % step == 0 && selected.length<maxN then
                let b : Seed := ⟨sh,slots,cs,k,z.val.act⟩
                let x := packed b y z.val rfl (inCatalog sh slots z.property)
                selected := ⟨b,x,y.price,!y.plain⟩::selected
  return (selected.reverse,total,promotion)

def main (args : List String) : IO Unit := do
  let depth := args[0]!.toNat!
  let maxN := args[1]!.toNat!
  let minBatch := args[2]!.toNat!
  let maxBatch := args[3]!.toNat!
  let input ← IO.FS.readFile "../../value/census/sample.txt"
  let rows := (input.trim.splitOn "\n").map fun s => (s.splitOn " ").map String.toInt!
  let counts ← IO.FS.readFile "report2.csv"
  let out ← IO.getStdout
  out.putStrLn "depth,batch,available,promos,ncase,nrun,nodes,leaves,ends,left,right,ns,truncated"
  for batch in [minBatch:maxBatch+1] do
    let sh := batches[batch]!
    let n := (((counts.splitOn "\n")[batch+1]!).splitOn ",")[3]!.toNat!
    let rows := ((rows.filter fun row => row.head! == (batch:Int)).map List.tail).take 256
    let (selected,found,promo) := sample sh rows maxN (max 1 ((n+maxN-1)/maxN))
    if found != n then throw (IO.userError s!"count mismatch {batch} {found} {n}")
    let mut i := 0
    for x in selected do
      i := i+1
      let t ← IO.monoNanosNow
      let entries := if x.prom then promotedRuns x.b x.y else [x.y]
      let s : Stats :=
        entries.foldl (fun acc y => tallySurvey depth x.b.cs x.b.k x.d (y.s.act.length+1) (frame y) acc) {}
      if s.nodes=0 && !entries.isEmpty then throw (IO.userError "unexpected failure")
      let u ← IO.monoNanosNow
      let cutoff := decide (s.nodes≥20000 ∨ (depth≥1 ∧ s.leaves≥32))
      out.putStrLn s!"{depth},{batch},{found},{promo},{i},{entries.length},{s.nodes},{s.leaves},{s.ends},{s.left},{s.right},{u-t},{cutoff.toNat}"
      out.flush
