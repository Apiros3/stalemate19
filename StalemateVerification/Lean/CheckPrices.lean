import CppCheckedData
import CppPriceCheck
import CppSetup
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

def main (args : List String) : IO Unit := do
  let lines ← IO.FS.lines (args.headD "prices.txt")
  let mut i := 0
  for line in lines do
    i := i+1
    let some row := ((line.splitOn " ").mapM String.toInt?).map List.toArray
      | throw (IO.userError "Expected integers")
    unless row.size=492 do throw (IO.userError "Field count")
    let (r,f,b) := proposal row
    unless r.groups.length=row[474]!.toNat && r.groups.length+b.keys.length=row[475]!.toNat do
      throw (IO.userError s!"Task count mismatch in record {i}")
    let n := row[0]!.toNat
    let startPos := if n=18 then start else darkStart
    unless wallCheck r f startPos (n/2) do
      throw (IO.userError s!"Record {i} failed the wall check")
    unless audit r f b do
      throw (IO.userError s!"Record {i} failed. Endpoints {endpoints r b}, edges {edgeCheck r f}")
  IO.println s!"Checked fixed squares, task prices and move inequalities for {i} configurations."
