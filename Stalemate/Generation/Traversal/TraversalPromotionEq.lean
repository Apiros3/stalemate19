import Stalemate.Generation.Traversal.TraversalPromotion
import Stalemate.Generation.Frames.FrameAll
import Stalemate.Generation.Frames.FrameWalkEq

namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open scoped Chess.Generator.Scan.Run Chess.Generator.Scan.Seed
open BitSearch.Fast
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

namespace Promo

theorem uniq {u v : BitSearch.U} {p : Chess.Generator.Cpp.Mask} (a : Rep u p) (b : Rep v p) :
    u=v := by
  apply word_ext
  intro i hi
  have mem := List.mem_range.mpr hi
  rw [←enumeration] at mem
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  have hs := (Groups.mem_bits s).mp hs
  exact Bool.eq_iff_iff.mpr ((a _ hs).trans (b _ hs).symm)

theorem canonical (f : Frame) : frame f.x=f := by
  cases f with
  | mk x o r m c ho hr hm hc =>
    rw [frame,Frame.mk.injEq]
    exact ⟨rfl,uniq (wordOf_eq _ _) ho,uniq (wordOf_eq _ _) hr,
      uniq (wordOf_eq _ _) hm,uniq (wordOf_eq _ _) hc⟩

theorem upgraded_eq (f : Frame) (k i t : Sq) (z : Kind) :
    upgraded f k i t z=frame (Seed.upgrade f.x k i t z) := (canonical _).symm

theorem count_req (f : Frame) (k i t : Sq) (z : Kind) :
    (BitSearch.pop (required f k t z) : Int) = (Seed.upgrade f.x k i t z).size :=
  (upgraded f k i t z).size_eq

theorem branch_eq (fn : Frame → Bool) (f : Frame) (k i t : Sq) (z : Kind) :
    branch fn f k i t z =
    (let y := Seed.upgrade f.x k i t z
     if y.size ≤ min f.x.s.a ((f.x.s.w:Int)-surchargeMove t) then [y] else []).all
      (fun x => fn (frame x)) := by
  simp only [branch,count_req f k i t z,upgraded_eq]
  split <;> simp

theorem open_eq (f : Frame) (t : Sq) (ht : t∈squares) :
    openSquare f f.size t=true ↔
      (¬f.x.s.occ t ∧ (f.x.size > f.x.s.w ∨ f.x.s.w=0 → t.2=7) ∧
        (f.x.size>f.x.s.m → f.x.s.req t) ∧ surchargeMove t ≤ f.x.s.w) := by
  rw [openSquare,decide_eq_true_eq,f.size_eq,f.noPiece_eq ht,f.rr t ht]

theorem all_same {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ t∈xs, p t=q t) : xs.all p=xs.all q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun a t u => (h t u) ▸ a t u,fun a t u => (h t u).symm ▸ a t u⟩

end Promo

theorem promotions_eq (fn : Frame → Bool) (b : Seed) (f : Frame) :
    promotions fn b f=(promotedRuns b f.x).all (fun x => fn (frame x)) := by
  simp only [promotions,promotedRuns,every_eq,List.all_flatMap]
  apply Promo.all_same
  intro i _
  apply Promo.all_same
  intro t ht
  split
  · next yes =>
    rw [if_pos ((Promo.open_eq f t ht).mp yes)]
    simp only [List.all_flatMap]
    apply Promo.all_same
    exact fun z _ => Promo.branch_eq fn f b.k i t z
  · next no => rw [if_neg (mt (Promo.open_eq f t ht).mpr no)]; rfl

#print axioms promotions_eq
end Chess.Generator.Scan.Rapid
