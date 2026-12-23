import IndexedMemo
import BitGeometry
open Chess Chess.Cpp

/-- Same CRC32C position bytes as the C++ slot selector. Correctness of
    Indexed.restart holds for every hash, including this one. -/
def crc (n : Node) : Nat := Id.run do
  let mut h : UInt32 := 0
  let mut j := 0
  for i in MemoDFS.ids do
    let s := ((MemoDFS.locate n i).map index).getD 64
    h := h ^^^ BitSearch.crcTable[65*j+s]!
    j := j+1
  return h.toNat

def main (args : List String) : IO Unit := do
  let lines ← IO.FS.lines (args.headD "restarts.txt")
  let out ← IO.getStdout
  for line in lines do
    let some xs := ((line.splitOn " ").mapM String.toInt?).map List.toArray
      | throw (IO.userError "Expected integers")
    unless xs.size == 414 && xs[0]! == 18 && xs[3]! == 0 do throw (IO.userError "Expected 18-ply input")
    let pot : Potential := ⟨xs[27]!,fun k s => xs[28+pieceIndex k*64+index s]!.toNat⟩
    let r := fromInput (xs.extract 4 27) pot
    let t ← IO.monoNanosNow
    let ans := if xs[2]! == 0 then Indexed.earlyRun r 18 1500000 else some (Indexed.cachedRun r crc 15 18)
    let (status,ct) := match ans with
      | none => (2,1500000)
      | some a => (a.found.toNat,a.nodes)
    unless status == xs[412]!.toNat && ct == xs[413]!.toNat do
      throw (IO.userError s!"Mismatch {xs[1]!}: {status} {ct}, expected {xs[412]!} {xs[413]!}")
    let u ← IO.monoNanosNow
    out.putStrLn s!"18 {xs[1]!} {xs[2]!} {status} {ct} {u-t}"
    out.flush
