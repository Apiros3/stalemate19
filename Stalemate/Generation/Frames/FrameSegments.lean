import Stalemate.Generation.Frames.FrameBranch

namespace Chess.Generator.Scan.Rapid
open Chess.Cpp

def branchAt (f g : CheckRow) (batch : Nat) (path : List Nat) :=
  match Split.select batch path with
  | none => false
  | some w => runWork f g w

/-- One hash table per input list, shared by all siblings in this task. -/
def portionRange (a b : List Raw) (batch : Nat) (path : List Nat) (base count : Nat) :=
  let f := Ticket.index a
  let g := Ticket.index b
  Ticket.rangeOK (fun j => branchAt f g batch (path++[j])) base count

def batchRange (a b : List Raw) (base count : Nat) :=
  let f := Ticket.index a
  let g := Ticket.index b
  Ticket.rangeOK (fun j => branchAt f g j []) base count

end Chess.Generator.Scan.Rapid
