import Stalemate.Generation.Frames.FrameState
namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open scoped Chess.Generator.Scan.Run Chess.Generator.Scan.Seed
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

abbrev Callback := Seed → Run → Bool

def promotedRuns (b : Seed) (x : Run) : List Run :=
  b.slotsToFill.flatMap fun i => squares.flatMap fun t =>
    if ¬x.s.occ t ∧ (x.size > x.s.w ∨ x.s.w=0 → t.2=7) ∧
        (x.size>x.s.m → x.s.req t) ∧ surchargeMove t ≤ x.s.w then
      [knight,rook,bishop].flatMap fun z =>
        let y := Seed.upgrade x b.k i t z
        if y.size ≤ min x.s.a ((x.s.w:Int)-surchargeMove t) then [y] else []
    else []

def process (fn : Callback) (b : Seed) (y : Budget) (z : Officer)
    (hy : y=prepare b) (hz : z=encoded b) :=
  if localCuts y z then
    if y.plain then
      if finalCuts y z then fn b (packed b y z hy hz) else true
    else (promotedRuns b (packed b y z hy hz)).all (fn b)
  else true

theorem inCatalog {cs : Option Bool} {k : Sq} {z : Officer}
    (sh : Bool × Nat) (slots : List Int) (hz : z∈catalog cs k) :
    z=encoded ⟨sh,slots,cs,k,z.act⟩ := by
  rw [catalog_eq cs k sh slots] at hz
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
  rfl

@[specialize] def runKing (fn : Callback) (sh : Bool × Nat) (slots : List Int) (cs : Option Bool) (k : Sq) :=
  let y := prepare ⟨sh,slots,cs,k,[]⟩
  if common y then
    (catalog cs k).attach.all fun z =>
      let b : Seed := ⟨sh,slots,cs,k,z.val.act⟩
      process fn b y z.val rfl (inCatalog sh slots z.property)
  else true

def original (odd even : CheckRow) (b : Seed) (y : Run) :=
  scanWalk b.cs b.k b.totalPrice
      (fun x => (x.offer 17 b.cs b.k b.totalPrice).all (checkOffer 17 odd) &&
                (x.offer 18 b.cs b.k b.totalPrice).all (checkOffer 18 even))
      (y.s.act.length+1) y

def fastKing (odd even : CheckRow) := runKing (original odd even)
end Chess.Generator.Scan.Rapid
