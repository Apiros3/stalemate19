import Stalemate.Generation.Frames.FrameWalk
import Stalemate.Generation.Frames.FrameTight

/-! Enumerate the same promotion slots and squares as promotedRuns.
    Test the demand after promotion by updating the four bitboards,
    and construct the upgraded Run only when the branch survives. -/
namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open scoped Chess.Generator.Scan.Run Chess.Generator.Scan.Seed
open BitSearch.Fast
set_option maxHeartbeats 400000
set_option maxRecDepth 15000

namespace Promo

def localDemand (z : Kind) (t : Sq) :=
  boardMask (squares.filter fun s => decide (Nearby z t s))

/-- All promotion kinds used in the loop already have cached neighborhoods
    in the ordinary officer table. -/
def near : Kind → Sq → BitSearch.U
  | knight => closeBits (1,0)
  | rook => closeBits (0,0)
  | bishop => closeBits (2,0)
  | z => localDemand z

theorem near_eq (z : Kind) (t : Sq) : Rep (near z t) (Nearby z t) := by
  have rest (v : Kind) : Rep (localDemand v t) (Nearby v t) := by
    intro s hs
    rw [localDemand,boardMask_eq _ hs,List.mem_filter,decide_eq_true_eq]
    exact and_iff_right hs
  cases z with
  | knight => exact closeBits_eq (1,0) t
  | bishop => exact closeBits_eq (2,0) t
  | rook => exact closeBits_eq (0,0) t
  | _ => exact rest _

def required (f : Frame) (k t : Sq) (z : Kind) :=
  (f.req &&& (~~~stamp t)) |||
    (if ignoredAt (f.add t) k t z then 0 else near z t &&& (~~~f.add t))

theorem required_eq (f : Frame) (k t : Sq) (z : Kind) :
    Rep (required f k t z) (updateReq f.x.s.occ f.x.s.req k t z) := by
  intro s hs
  rw [required,bit_or,Bool.or_eq_true,bit_and,Bool.and_eq_true,bit_clear hs,stamp_eq t _ hs,f.rr _ hs]
  split
  · next yes =>
    have pos := (ignoredAt_eq (f.add_eq t) _ _ _).mp yes
    simp [updateReq,bit_z,pos]
  · next no =>
    have neg := mt (ignoredAt_eq (f.add_eq t) k t z).mpr no
    rw [bit_and,Bool.and_eq_true,bit_clear hs,f.add_eq t _ hs,near_eq z t s hs]
    simp [updateReq,neg,hs]

@[inline] def upgraded (f : Frame) (k i t : Sq) (z : Kind) : Frame :=
  ⟨Seed.upgrade f.x k i t z, f.add t, required f k t z, f.maybe, f.caps &&& (~~~stamp t),
   f.add_eq t,required_eq f k t z,f.rm,f.less_eq t⟩

@[inline] def branch (fn : Frame → Bool) (f : Frame) (k i t : Sq) (z : Kind) : Bool :=
  if (BitSearch.pop (required f k t z) : Int) ≤ min f.x.s.a ((f.x.s.w:Int) - surchargeMove t)
  then fn (upgraded f k i t z)
  else true

@[inline] def openSquare (f : Frame) (sz : Int) (t : Sq) :=
  decide (f.noPiece t=true ∧ (sz > f.x.s.w ∨ f.x.s.w=0 → t.2=7) ∧
    (sz>f.x.s.m → bit f.req (index t)=true) ∧ surchargeMove t ≤ f.x.s.w)

end Promo

@[noinline] def promotions (fn : Frame → Bool) (b : Seed) (f : Frame) : Bool :=
  let sz := f.size
  every (fun i => every (fun t =>
    if Promo.openSquare f sz t then
      every (Promo.branch fn f b.k i t) [knight,rook,bishop]
    else true) squares) b.slotsToFill

end Chess.Generator.Scan.Rapid
