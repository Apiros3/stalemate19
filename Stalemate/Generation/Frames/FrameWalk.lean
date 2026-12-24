import Stalemate.Generation.Frames.Frame
/-! Officer recursion with square tests and counts supplied by the masks.
    The Run is kept for output and for the off-board fallback. -/
namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open scoped Chess.Generator.Scan.Run
open BitSearch.Fast
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace Frame
variable (f : Frame)

def first := bitOrder.find? fun t => bit f.req (index t)
def size : Int := BitSearch.pop f.req
def cap : Int := BitSearch.pop (f.caps &&& low)
def tax : Int := BitSearch.pop (f.caps &&& taxed)
def save := min f.cap ((BitSearch.pop (f.req &&& f.caps):Int) + f.x.s.w - f.size)
def slack : Int := f.x.s.w - max f.size (f.x.s.h + f.x.s.a - 9)

def check (d : Nat) :=
  decide (f.size ≤ f.x.s.m ∧ f.x.s.h + f.x.s.a - f.x.s.m < 9 ∧
    f.x.s.h + f.x.s.a + f.x.s.d + f.cap - f.x.s.w - f.save ≤ 9 ∧
    (d:Int) + f.cap + f.tax ≤ 9 + 2*f.save)

def noPiece (t : Sq) :=
  !(bit f.occ (index t))

@[noinline] def branches (cs : Option Bool) (k : Sq) : List Frame :=
  let u := f.first
  let lost := if u=none then f.x.s.act.head?.toList.map f.drop else []
  let slack := f.slack
  if slack<0 then lost else
  lost ++ f.x.s.act.flatMap fun i =>
    squares.flatMap fun t =>
      if ((u=none ∧ f.x.s.act.head?=some i) ∨ u=some t) ∧ f.noPiece t=true ∧ t≠refSquare cs i ∧
          (fare cs i t : Int) ≤ min (f.x.s.w:Int) (slack+1) then
        if (BitSearch.pop (f.required k i t):Int) ≤ min ((f.x.s.w:Int)-fare cs i t) (f.x.s.a-1)
        then [f.place cs k i t] else []
      else []

def search (cs : Option Bool) (k : Sq) (d : Nat) (onDone : Run → Bool) : Nat → Frame → Bool
  | 0, _ => true
  | fuel+1, y =>
    if y.x.s.act=[] ∨ y.x.s.w=0 then
      if y.first=none then onDone y.terminal else true
    else if y.check d then
      (y.branches cs k).all (search cs k d onDone fuel)
    else true

end Frame

@[noinline] def rapidWalk (cs : Option Bool) (k : Sq) (d : Nat) (onDone : Run → Bool) (fuel : Nat) (y : Run) :=
  Frame.search cs k d onDone fuel (frame y)

end Chess.Generator.Scan.Rapid
