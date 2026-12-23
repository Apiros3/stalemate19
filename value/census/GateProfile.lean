import ScanCombined
/-! Time the actual production guards on a fixed deterministic sample.
    Each input is checked against Pawnset.choices and State.next before timing. -/
open Chess Chess.Generator Chess.Generator.Scan Chess.Kind Chess.Cpp Chess.Ledger
open Chess.Endpoint Chess.Reconstruct Chess.Generator.Cpp

def valid (supp : Bool) : List Sq → Pawnset.State → List Int → Bool
  | [],s,[] => decide (s.rem=0 ∧ s.miss≤9 ∧ s.d+s.e≤9 ∧ (supp=true → ↑s.saved≠s.d+s.e))
  | a::ids, s, c::cs =>
    decide (s.miss≤9 ∧ s.d+s.e≤9 ∧ c∈Pawnset.choices a s.rem s.prom ∧
         Pawnset.pcost a c ≤ s.rem ∧ (0≤c → Keys.dest c ∉ s.used)) &&
      valid supp ids (s.next supp a c) cs
  | _,_,_ => false

structure Counts where
  keys : Nat := 0
  kings : Nat := 0
  common : Nat := 0
  budget : Nat := 0
  active : Nat := 0
  cuts : Nat := 0
  entries : Nat := 0

@[noinline] def bench (level : Nat) (sh : Bool × Nat) (rows : List (List Int)) : Counts := Id.run do
  let mut count : Counts := {}
  for slots in rows do
    count := { count with keys:=count.keys+1 }
    for cs in modes do
      for k in squares.filter (fun k => decide
        (k ∉ Pawnset.taken slots ∧ sh.2 + trip officerDistance cs k (4,0) king ≤ 9)) do
        count := { count with kings:=count.kings+1 }
        if level≥1 && Gate.fastCommon ⟨sh,slots,cs,k,[]⟩ then
          count := { count with common:=count.common+1 }
          if level≥2 then
            for z in (show List (List Sq × Int) from (Gate.bank cs).run k) do
              let b := Seed.mk sh slots cs k z.1
              if z.2 ≤ min 7 (b.remain:Int) then
                count := { count with budget:=count.budget+1 }
                if Gate.active b then
                  count := { count with active:=count.active+1 }
                  if level==3 && b.cuts then count := { count with cuts:=count.cuts+1 }
                  if level==4 then count := { count with entries:=count.entries+b.entries.length }
  return count

def main (args : List String) : IO Unit := do
  let level := args[0]!.toNat!
  let maxRows := args[1]!.toNat!
  let minBatch := args[2]!.toNat!
  let maxBatch := args[3]!.toNat!
  let input ← IO.FS.readFile "sample.txt"
  let rows := (input.trim.splitOn "\n").map fun s => (s.splitOn " ").map String.toInt!
  let out ← IO.getStdout
  out.putStrLn "level,batch,vectors,kings,common,budget,active,cuts,entries,ns"
  for batch in [minBatch:maxBatch+1] do
    let sh := batches[batch]!
    let sample := ((rows.filter fun row => row.head! == (batch:Int)).map List.tail).take maxRows
    if !sample.all (valid sh.1 pawns {rem:=sh.2}) then throw (IO.userError "invalid sample key")
    let t ← IO.monoNanosNow
    let c := bench level sh sample
    let u ← IO.monoNanosNow
    out.putStrLn s!"{level},{batch},{c.keys},{c.kings},{c.common},{c.budget},{c.active},{c.cuts},{c.entries},{u-t}"
    out.flush
