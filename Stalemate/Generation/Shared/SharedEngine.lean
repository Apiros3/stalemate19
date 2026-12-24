import Stalemate.Generation.Traversal.TraversalEngine
import Stalemate.Generation.Shared.SharedWalk
import Stalemate.Generation.Shared.SharedPlan
import Stalemate.Generation.Shared.SharedFee
import Stalemate.Generation.Shared.SharedOptional
namespace Chess.Generator.Scan.Sprint
open Chess.Kind Ledger Endpoint Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp Chess.Post
open Rapid
open scoped Run
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000

/-- Evaluate a common price once, retaining the original function at every other budget. -/
@[noinline] def postpone (f : Unit → Bool) : Thunk Bool := Thunk.mk f

structure Reuse where
  run : Int → Bool

@[noinline] def reuse (k : Int) (f : Int → Bool) : Reuse :=
  let share := postpone fun _ => f k
  ⟨fun n => if k=n then share.get else f n⟩

structure Panel where
  plain : Thunk Bool
  light : Int → Bool
  strong : Int → Bool

@[noinline] def panel (a : Raw) (st : GState) (d : Nat) : Panel :=
  let v := prepare a
  let rates := Rates.home a
  let paid := decide (0<st.d)
  let js := v.assign
  let cover := postpone fun _ => v.rapidSimple (9-(d:Int))
  ⟨cover,
   (reuse (levy false st d (freeWhite a)) (v.rushTrial js (Rates.metric false rates) paid)).run,
   (reuse (levy true st d ((st.w:Int)-getF a 22)) (v.rushTrial js (Rates.metric true rates) paid)).run⟩

@[noinline] def adjusted (row : Raw) (st : GState) :=
  let costs := Capture.Sprint.prices row
  let v := prepare row
  v.rushTrial v.assign costs.2 (decide (0<st.d))
    (2*(9-st.losses)+getF row 17-costs.1-st.d)

def review (common : Panel) (row : Raw) (st : GState) (d : Nat) (go : CheckRow) :=
  let spare := freeWhite row
  let left := levy true st d ((st.w:Int)-getF row 22)
  let right := levy true st d spare
  if decide (0≤spare ∧ d≤9) && common.plain.get &&
     common.light (levy false st d spare) && common.strong left &&
     (decide (left=right) || common.strong right) &&
     adjusted row st &&
     Match.Scan.Fast.sprint row spare.toNat (leftQuiet st) (9-d)
  then go row else true

def pair (odd even : CheckRow) (x : Run) (cs : Option Bool) (d u : Nat)
    {sub : List Sq} (p : RushPlan x sub) :=
  let a := rushFiling p 18 cs u
  let common := panel a x.s d
  (if (u:Int) ≤ (x.s.w:Int)-(18-(17:Int)) then review common (rushFiling p 17 cs u) x.s d odd else true) &&
  (if (u:Int) ≤ (x.s.w:Int)-(18-(18:Int)) then review common a x.s d even else true)

@[noinline] def rushPrice (x : Run) (cs : Option Bool) : Thunk (List Nat) :=
  Thunk.mk fun _ => rushFee x cs

@[noinline] def rushTogether (odd even : CheckRow) (cs : Option Bool) (k : Sq) (d : Nat)
    (x : Run) (r : RushRows x) (ss : List (List Sq)) :=
  let costs := rushPrice x cs
  ss.all fun sub =>
    let p := rushPlan r sub
    if rushFeasible p k d 0 then
      costs.get.all fun u =>
        if rushFeasible p k d u then pair odd even x cs d u p else true
    else true

@[noinline] def rushEndpoint (odd even : CheckRow) (cs : Option Bool) (k : Sq) (d : Nat) (f : Frame) :=
  let ss := fastFrameEnd f k
  if ss.isEmpty then true else
    let x := Rapid.Sprint.terminal16 f
    let ps := endpointPawns x
    let fs := ps.filter fun u => decide (¬x.s.occ (ahead u))
    let r : RushRows x := ⟨f,rfl,Indexed.emissions x f,ps,fs,⟨rfl,rfl,rfl⟩⟩
    rushTogether odd even cs k d x r ss

def priced (odd even : CheckRow) (d : Nat) (b : Seed) (f : Frame) :=
  rushSearch b.cs b.k d (rushEndpoint odd even b.cs b.k d) (f.x.s.act.length+1) f

def runSeed (odd even : CheckRow) (b : Seed) (f : Frame) :=
  priced odd even (cachedTotal b) b f

@[noinline] def pricedCommit (odd even : CheckRow) (b : Seed) (y : Budget) (z : Officer)
    (hy : y=Rapid.prepare b) (hz : z=encoded b) :=
  let f := seedFrame b y z hy hz
  let fn := priced odd even y.price b
  if y.plain then fn f else promotions fn b f

def pricedTight (odd even : CheckRow) (sh : Bool × Nat) (ls : List Int)
    (f : Fixed) (hf : f=fixed sh ls) (cs : Option Bool) (k : Sq) :=
  let y := budget f sh.2 cs k
  if common y && Rapid.viable y then
    let l := limits y
    every (fun z : {z // z∈catalog cs k} =>
      if allows y l z.val then
        let b : Seed := ⟨sh,ls,cs,k,z.val.act⟩
        pricedCommit odd even b y z.val (by unfold y;rw [hf];rfl) (inCatalog sh ls z.property)
      else true) (catalog cs k).attach
  else true

def rushSlots (odd even : CheckRow) (sh : Bool × Nat) (ls : List Int) :=
  let f := fixed sh ls
  modes.all fun cs => (kingSquares sh.2 ls cs).all (pricedTight odd even sh ls f rfl cs)

def rushWork (odd even : CheckRow) (w : Split.Work) :=
  calls w.sh.1 w.todo w.state fun tail => rushSlots odd even w.sh (w.done ++ tail)

end Chess.Generator.Scan.Sprint
