import TicketQuick
import SprintEngine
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


/-- Follow the unique requested pawn choices, recording their child indices. -/
def locate (sh : Bool × Nat) (row : List Int) : Option (List Nat × Split.Work) := do
  let mut w := Split.first sh
  let mut path := []
  for x in row do
    let cs := Split.children w
    let j := cs.findIdx (fun v => v.done==w.done++[x])
    w ← cs[j]?
    path := j::path
  guard (w.todo.isEmpty && w.done==row)
  return (path.reverse,w)

@[extern "sample_time"] opaque cpu : Bool → IO UInt64

def main (args : List String) : IO Unit := do
  let maxN := args[0]!.toNat!
  let input ← IO.FS.readFile args[1]!
  let rows := (input.trim.splitOn "\n").map fun s => (s.splitOn " ").map String.toInt!
  let o0 := Ticket.index (← readWindow "../scale/inputs/full17.txt")
  let e0 := Ticket.index (← readWindow "../scale/inputs/full18.txt")
  let o := fun r => o0 r || Ticket.Quick.run .reference 17 r
  let e := fun r => e0 r || Ticket.Quick.run .reference 18 r
  let out ← IO.getStdout
  out.putStrLn "batch,number,ns,ok,path"
  for arg in args.tail.tail do
    let batch := arg.toNat!
    let sh := batches[batch]!
    let rs := ((rows.filter fun row => row.head! == (batch:Int)).map List.tail).take maxN
    let mut i := 0
    for r in rs do
      let some (path,w) := locate sh r | throw (IO.userError "bad path")
      i := i+1
      let t ← cpu true
      let ok := Chess.Generator.Scan.Sprint.work o e w
      let u ← cpu ok
      let s := String.intercalate " " (path.map toString)
      out.putStrLn s!"{batch},{i},{u-t},{ok},{s}"
      if !ok then throw (IO.userError "coverage failure")
      if i%8=0 then out.flush
    out.flush
