import VFastAudit
open Chess Chess.Cpp Chess.Ledger Chess.Groups

def gatherKeys (r : Config) : List OfferKey :=
  let keys := origins.flatMap fun i =>
    let order := if i.1 < ((r.tg i).getD ⟨(0,0),.pawn⟩).square.1 then files else files.reverse
    (order.map (fun j => (i,j))).filter (crossed r)
  keys.take (16-r.groups.length)

def proposal (xs : Array Int) : Config × Surface × Bids :=
  let pot : Potential := ⟨xs[24]!,fun k s => xs[25+pieceIndex k*64+index s]!.toNat⟩
  let r := fromInput (xs.extract 1 24) pot
  let f : Surface := ⟨fun s => xs[409]!.toNat.testBit (index s),fun s => xs[410+index s]!.toNat⟩
  let keys := gatherKeys r
  let bids : Bids := ⟨fun g => xs[476+r.groups.idxOf g]!.toNat,keys,
    fun x => xs[476+r.groups.length+keys.idxOf x]!.toNat⟩
  (r,f,bids)

open Chess Chess.Cpp Chess.Cpp.Victim
def main (argv : List String) : IO Unit := do
  let raw ← IO.FS.readFile argv[0]!
  let lines := ((raw.splitOn "\n").filter (·!="")).take ((argv[1]?.bind String.toNat?).getD 32)
  for line in lines, i in [:lines.length] do
    let data := (((line.trim.splitOn " ").filter (·!="")).map fun s=>s.toInt!).toArray
    if data.size != 492 then throw (IO.userError "Wrong column count")
    let x := data.extract 1 24
    let result := Exec.evaluateRow x
    let f := result.2
    let (cfg, _, bids) := proposal data
    if (result.1 : Int) > data[18]! then throw (IO.userError s!"Unexpected reserve {i}")
    if !audit cfg f bids then throw (IO.userError s!"Price audit failed {i}")
    let mut failures := 0
    for k in [:64] do
      let pos := decodeSq k
      let w := data[409]!.toNat.testBit k
      let v := data[410+k]!.toNat
      let y := f.death pos
      if f.wall pos != w || y != v then
        IO.println s!"row {i} square {k} wall {f.wall pos}/{w} death {y}/{v}"
        failures := failures+1
    if failures>0 then throw (IO.userError s!"Mismatch at {failures} squares")
    IO.println s!"row {i} OK"
