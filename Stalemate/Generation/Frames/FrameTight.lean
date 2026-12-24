import Stalemate.Generation.Frames.FrameRun
import Stalemate.Generation.Fees.CostCalls
/-! Share pawn expenditures across king calls. Combine the two ordinary
    entry checks before allocating any Run or Seed records. -/
namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open scoped Chess.Generator.Scan.Run Chess.Generator.Scan.Seed
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

structure Fixed where
  ps : List Sq
  h : Nat
  d : Nat
  price : Nat
  plain : Bool

@[noinline] def fixed (sh : Bool × Nat) (slots : List Int) : Fixed :=
  let b := Seed.mk sh slots none (4,0) []
  ⟨Pawnset.taken slots,account b.value (fun _ => Pawnset.lost) pawns,account b.value dd pawns,
    cachedTotal b,decide (b.slotsToFill=[])⟩

@[noinline] def budget (f : Fixed) (d : Nat) (cs : Option Bool) (k : Sq) : Budget :=
  let mobile := Gate.loose k f.ps
  let caps := Gate.fronts k f.ps mobile
  let ps : Pawns := ⟨boardMask f.ps,boardMask caps,boardMask (Gate.liable mobile caps)⟩
  ⟨ps,BitSearch.pop (ps.caps &&& low),BitSearch.pop (ps.caps &&& taxed),
   BitSearch.pop ps.own,BitSearch.pop (ps.own &&& low),f.h,
   9 - d - trip officerDistance cs k (4,0) king,f.d,f.price,f.plain⟩

structure Limits where
  home : Int
  maxA : Int
  maxN : Int
  maxI : Int
  maxJ : Int
  extra : Int

def limits (y : Budget) : Limits :=
  let w : Int := y.w
  let x : Int := if y.plain then 0 else 1
  ⟨min 7 w,min (8+w-y.h) (9+w-y.h-y.d),w+x,9+2*w-y.h-y.d-y.cap,
    9+2*w-y.price-y.cap-y.tax,x⟩

def viable (y : Budget) : Bool :=
  decide (y.h<9 ∧ (y.plain=true → y.own ≤ y.w ∧
      (y.price:Int)+y.cap+y.tax ≤ 9+2*y.cap))

@[inline] def allows (y : Budget) (l : Limits) (z : Officer) : Bool :=
  decide (z.home ≤ l.home ∧ z.amount ≤ l.maxA ∧ z.frozen &&& y.ps.taken=0 ∧
    (let n := size y z
     n ≤ l.maxN ∧ n ≤ z.amount+l.extra ∧
     (let j := n-(BitSearch.pop (needBits y z &&& y.ps.caps):Int)
      z.amount+j ≤ l.maxI ∧ (y.plain=true → 2*j ≤ l.maxJ))))

@[specialize] def every {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | a::l => p a && every p l

@[noinline] def commit (fn : Callback) (b : Seed) (y : Budget) (z : Officer)
    (hy : y=prepare b) (hz : z=encoded b) : Bool :=
  let x := packed b y z hy hz
  if y.plain then fn b x else (promotedRuns b x).all (fn b)

@[specialize] def runTight (fn : Callback) (sh : Bool × Nat) (slots : List Int)
    (f : Fixed) (hf : f=fixed sh slots) (cs : Option Bool) (k : Sq) :=
  let y := budget f sh.2 cs k
  if common y && viable y then
    let l := limits y
    every (fun z : {z // z∈catalog cs k} =>
      if allows y l z.val then
        let b : Seed := ⟨sh,slots,cs,k,z.val.act⟩
        commit fn b y z.val (by unfold y;rw [hf];rfl) (inCatalog sh slots z.property)
      else true) (catalog cs k).attach
  else true

@[specialize] def runAll (fn : Callback) (sh : Bool × Nat) (slots : List Int) :=
  let f := fixed sh slots
  modes.all fun cs => (kingSquares sh.2 slots cs).all (runTight fn sh slots f rfl cs)
end Chess.Generator.Scan.Rapid
