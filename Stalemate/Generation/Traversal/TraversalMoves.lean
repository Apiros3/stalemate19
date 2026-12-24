import Stalemate.Generation.Traversal.TraversalFirst
import Stalemate.Generation.Frames.FrameTight

/-! Iterate the one requested square if there is one. Otherwise only
    the head of the active list can move, and its reachable squares
    are cached separately for each remaining fare limit. -/
namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open BitSearch.Fast
open Victim.Exec
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace Sprint

def outlay (cs : Option Bool) (i : Sq) (limit : Int) :=
  squares.filter fun t => decide (t ≠ refSquare cs i ∧ (fare cs i t:Int) ≤ limit)

structure Tariff where
  destinations : Int → List Sq
  charge : Box Nat

@[noinline] def tariff (cs : Option Bool) (i : Sq) : Tariff :=
  let rate := cache (fare cs i)
  let choices := cache fun p => outlay cs i (index p)
  ⟨fun n => if 0 ≤ n ∧ n < 64 then choices.run (xy n.toNat) else outlay cs i n, rate⟩

@[never_extract,noinline] def table (cs : Option Bool) :=
  cache fun i => Thunk.mk fun _ => tariff cs i

def menus : Option Bool → Thunk (Box (Thunk Tariff))
  | none => ⟨fun _ => table none⟩
  | some false => ⟨fun _ => table (some false)⟩
  | some true => ⟨fun _ => table (some true)⟩

def menu (cs : Option Bool) (i : Sq) := ((menus cs).get.run i).get

theorem menu_eq (cs : Option Bool) (i : Sq) : menu cs i = tariff cs i := by
  unfold menu
  have a : (menus cs).get.run=fun j => Thunk.mk (fun _ => tariff cs j) := by
    rcases cs with _|(_|_) <;> exact cache_eq _
  rw [a]
  rfl

theorem dest_eq (cs : Option Bool) (i : Sq) (n : Int) :
    (menu cs i).destinations n = outlay cs i n := by
  simp only [menu_eq,tariff,cache_eq]
  split
  · congr 1
    unfold xy index
    dsimp
    omega
  · rfl

theorem charge_eq (cs : Option Bool) (i : Sq) :
    (menu cs i).charge.run=fare cs i := by
  simp only [menu_eq,tariff,cache_eq]

@[inline] def put (cont : Frame → Bool) (f : Frame) (cs : Option Bool) (k i t : Sq) (price : Nat) :=
  if (BitSearch.pop (f.required k i t):Int) ≤ min ((f.x.s.w:Int)-price) (f.x.s.a-1)
  then cont (f.place cs k i t) else true

@[inline] def single (cont : Frame → Bool) (f : Frame) (cs : Option Bool)
    (k i t : Sq) (limit : Int) :=
  let price := (menu cs i).charge.run t
  if t≠refSquare cs i ∧ (price:Int) ≤ limit
  then put cont f cs k i t price else true

@[noinline] def free (cont : Frame → Bool) (f : Frame) (cs : Option Bool)
    (k i : Sq) (limit : Int) :=
  let tab := menu cs i
  every (fun t => if f.noPiece t then put cont f cs k i t (tab.charge.run t) else true)
    (tab.destinations limit)

@[noinline] def advance (cont : Frame → Bool) (f : Frame) (cs : Option Bool) (k : Sq) :=
  let slack := f.slack
  let limit := min (f.x.s.w:Int) (slack+1)
  match next f.req with
  | none =>
    match f.x.s.act.head? with
    | none => true
    | some i => cont (f.drop i) && (if slack<0 then true else free cont f cs k i limit)
  | some t =>
    if slack<0 then true
    else if f.noPiece t then every (fun i => single cont f cs k i t limit) f.x.s.act
    else true

end Sprint
end Chess.Generator.Scan.Rapid
