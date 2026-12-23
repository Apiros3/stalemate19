import TicketQuick
import ScanWitness
open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket

def natArg (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "Expected a nonnegative integer")
  return n

def window (n : Nat) : IO Unit := do
  unless n==17 || n==18 do throw (IO.userError "Expected window 17 or 18")

def modeArg (s : String) : IO Mode := do
  match s with
  | "prices" => return .prices
  | "reference" => return .reference
  | "bitboard" => return .bitboard
  | _ => throw (IO.userError "Expected prices, reference or bitboard")

def file (s : String) : IO String := do
  let v ← IO.FS.readFile s
  return if v.endsWith "\n" then v.dropRight 1 else v

def main (args : List String) : IO Unit := do
  let t ← IO.monoNanosNow
  match args with
  | "subtree"::batch::rest =>
    let b ← natArg batch
    let trail ← rest.mapM natArg
    let some z := Split.select b trail | throw (IO.userError "Bad path")
    unless Split.verified z do throw (IO.userError "Branch failed")
    IO.println s!"subtree {b} {trail} {(← IO.monoNanosNow)-t}"
  | cmd::m::n::size::[path] =>
    let b ← modeArg m
    let w ← natArg n
    let k ← natArg size
    let s ← file path
    let ok ← match cmd with
      | "leaf" => pure (Quick.check b w k s)
      | "baseline" => pure (Ticket.leaf b w k s)
      | "original" => pure (match lines s with
         | none => false
         | some xs => decide ((w=17 ∨ w=18) ∧ 0<k ∧ xs.length=k) && xs.all (ok b w))
      | _ => throw (IO.userError "Unknown command")
    let dt := (← IO.monoNanosNow)-t
    unless ok do throw (IO.userError "Rejected leaf")
    IO.println s!"{m} {w} {k} {dt}"
  | [kind,n,path] =>
    unless kind=="profile" || kind=="slow" do throw (IO.userError "Expected profile or slow")
    let w ← natArg n
    window w
    let some rs := lines (← file path) | throw (IO.userError "Invalid input")
    for r in rs, i in [:rs.length] do
      let a ← IO.monoNanosNow
      let xs := Chess.Cpp.alternatives r
      let surface := xs.map (if kind=="slow" then Victim.Exec.evaluateRow else Victim.Exec.Fast.evaluateRow)
      let b ← IO.monoNanosNow
      let bids := (xs.zip surface).map fun (x,o) => if kind=="slow" then Propose.build x o else Grid.propose x o
      let c ← IO.monoNanosNow
      let clean := (xs.zip (surface.zip bids)).all fun (x,o,p) =>
        (o.1:Int) > getF x 17 || (if kind=="slow" then audit (fromInput x p.potential) o.2 p.bids else
           endpoints (fromInput x p.potential) p.bids && Grid.edges (fromInput x p.potential) o.2)
      let d ← IO.monoNanosNow
      unless clean do throw (IO.userError s!"Audit failed at {i}")
      let fetch := fun y => ((xs.zip bids).find? (fun p => p.1 == y)).map (·.2.potential) |>.getD Propose.blank
      let ans := BitSearch.Fast.fastRestart (fun y => config BitSearch.geometry y (fetch y)) r w
      let e ← IO.monoNanosNow
      if ans.found then throw (IO.userError s!"Positive at {i}")
      IO.println s!"{i} {b-a} {c-b} {d-c} {e-d} {ans.nodes}"
  | ["grid"] =>
    unless BitSearch.Fast.Load.boardPrices BitSearch.geometry do throw (IO.userError "Geometry mismatch")
    IO.println s!"grid {(← IO.monoNanosNow)-t}"
  | _ => throw (IO.userError "Expected leaf MODE WINDOW LENGTH PATH, profile WINDOW PATH, subtree BATCH [CHILD ...], or grid")
