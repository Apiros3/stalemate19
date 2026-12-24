import Stalemate.Generation.Traversal.TraversalPlan
import Stalemate.Generation.Traversal.TraversalCheck
import Stalemate.Generation.Traversal.TraversalTerminal
import Stalemate.Generation.Traversal.TraversalEnd
import Stalemate.Generation.Fees.FeeSolo
import Stalemate.Generation.Traversal.TraversalMatch

namespace Chess.Generator.Scan.Sprint
open Chess.Kind Ledger Endpoint Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp Chess.Post
open Rapid
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

@[noinline] def inspect (n : Nat) (go : CheckRow) (x : Run) (cs : Option Bool)
    (d u : Nat) (sub : List Sq) (db : DecidablePred (block x.s sub)) (dr : DecidablePred (requested x.s sub)) :=
  let row := filing x sub n cs u db dr
  if decide (0≤freeWhite row ∧ d≤9) then
    let v := prepare row
    if v.simple (9-(d:Int)) && v.checks x.s d &&
      Match.Scan.Fast.sprint row (freeWhite row).toNat (leftQuiet x.s) (9-d)
    then go row else true
  else true

@[noinline] def priceThunk (x : Run) (cs : Option Bool) : Thunk (List Nat) :=
  Thunk.mk fun _ => soloFee x cs

def together (odd even : CheckRow) (cs : Option Bool) (k : Sq) (d : Nat)
    (x : Run) (ss : List (List Sq)) :=
  let costs := priceThunk x cs
  ss.all fun sub =>
    let db := (directBlock x sub).read
    let dr := (requestList x sub db).read
    if feasible x sub k d 0 db dr then
      costs.get.all fun u =>
        if feasible x sub k d u db dr then
          (if (u:Int) ≤ (x.s.w:Int)-(18-(17:Int)) then inspect 17 odd x cs d u sub db dr else true) &&
          (if (u:Int) ≤ (x.s.w:Int)-(18-(18:Int)) then inspect 18 even x cs d u sub db dr else true)
        else true
    else true

@[noinline] def endpoint (odd even : CheckRow) (cs : Option Bool) (k : Sq) (d : Nat) (f : Frame) :=
  let ss := fastFrameEnd f k
  if ss.isEmpty then true else together odd even cs k d (Rapid.Sprint.terminal16 f) ss

def search (odd even : CheckRow) (b : Seed) (f : Frame) :=
  let d := cachedTotal b
  sprintSearch b.cs b.k d (endpoint odd even b.cs b.k d) (f.x.s.act.length+1) f

def slots (odd even : CheckRow) (sh : Bool × Nat) (ls : List Int) :=
  sprintAll (search odd even) sh ls

def work (odd even : CheckRow) (w : Split.Work) :=
  calls w.sh.1 w.todo w.state fun tail => slots odd even w.sh (w.done ++ tail)

end Chess.Generator.Scan.Sprint
