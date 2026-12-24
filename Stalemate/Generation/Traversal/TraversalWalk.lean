import Stalemate.Generation.Traversal.TraversalPromotion
import Stalemate.Generation.Traversal.TraversalGuide
namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open BitSearch.Fast
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

def sprintSearch (cs : Option Bool) (k : Sq) (d : Nat) (onDone : Frame → Bool) : Nat → Frame → Bool
  | 0, _ => true
  | fuel+1, f =>
    if f.x.s.act=[] ∨ f.x.s.w=0 then
      if f.req=0 then onDone f else true
    else if f.check d then
      Sprint.leap (sprintSearch cs k d onDone fuel) f cs k
    else true

@[noinline] def sprintWalk (cs : Option Bool) (k : Sq) (d : Nat) (onDone : Frame → Bool)
    (fuel : Nat) (y : Run) := sprintSearch cs k d onDone fuel (frame y)

abbrev Framed := Seed → Frame → Bool

def seedFrame (b : Seed) (y : Budget) (z : Officer)
    (hy : y=prepare b) (hz : z=encoded b) : Frame :=
  ⟨packed b y z hy hz, occupiedBits y z, needBits y z, z.ignored, y.ps.caps,
    by rw [packed_eq, hy,hz]; exact occupied_eq b,
    by rw [packed_eq, hy,hz]; exact need_eq b,
    by rw [packed_eq, hz]; exact ignored_eq b,
    by rw [packed_eq, hy]; exact fun _ hs => caps_eq b hs⟩

@[noinline] def sprintCommit (fn : Framed) (b : Seed) (y : Budget) (z : Officer)
    (hy : y=prepare b) (hz : z=encoded b) : Bool :=
  let f := seedFrame b y z hy hz
  if y.plain then fn b f else promotions (fn b) b f

@[specialize] def sprintTight (fn : Framed) (sh : Bool × Nat) (slots : List Int)
    (f : Fixed) (hf : f=fixed sh slots) (cs : Option Bool) (k : Sq) :=
  let y := budget f sh.2 cs k
  if common y && viable y then
    let l := limits y
    every (fun z : {z // z∈catalog cs k} =>
      if allows y l z.val then
        let b : Seed := ⟨sh,slots,cs,k,z.val.act⟩
        sprintCommit fn b y z.val (by unfold y;rw [hf];rfl) (inCatalog sh slots z.property)
      else true) (catalog cs k).attach
  else true

@[specialize] def sprintAll (fn : Framed) (sh : Bool × Nat) (slots : List Int) :=
  let f := fixed sh slots
  modes.all fun cs => (kingSquares sh.2 slots cs).all (sprintTight fn sh slots f rfl cs)

end Chess.Generator.Scan.Rapid
