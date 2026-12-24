import Stalemate.Generation.Traversal.TraversalGuide
import Stalemate.Generation.Frames.FrameAll
namespace Chess.Generator.Scan.Rapid.Sprint
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open BitSearch.Fast Victim.Exec
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

theorem freeBits (u : BitSearch.U) (xs : List Sq) (good : ∀ t∈xs,t∈squares) :
    (boardMask xs &&& u == 0)=xs.all (fun s => !(bit u (index s))) := by
  have rep : Rep (boardMask xs &&& u) (fun s => s∈xs ∧ bit u (index s)=true) := by
    intro s hs
    rw [bit_and,Bool.and_eq_true,boardMask_eq _ hs]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,rep.empty,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  exact ⟨fun h s hs on => h _ (good _ hs) ⟨hs,on⟩,fun h s _ a => h s a.1 a.2⟩

theorem emptyRay (u : BitSearch.U) (xs : List Sq) (good : ∀ t∈xs,t∈squares) :
    (boardMask xs &&& (~~~u) != 0)=xs.any (fun s => !(bit u (index s))) := by
  rw [bne,freeBits _ _ good]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',Bool.eq_false_iff,List.all_eq_true,List.any_eq_true,ne_eq]
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro s hs
    rw [bit_clear (good _ hs)]
    exact fun ne => no ⟨_,hs,ne⟩
  · rintro ⟨s,hs,ne⟩ a
    exact a s hs ((bit_clear (good _ hs)).mpr ne)

variable (cs : Option Bool) (k i t : Sq) (f : Frame)

theorem guide_ignorable (u : BitSearch.U) :
    (guide cs k i t).ignorable u=ignoredAt u k t (baseKind i.1) := by
  let r := (Gate.allRays.run k).run t
  have back (s) (hs : s∈r.back) : s∈squares := by
    simp only [r,Gate.allRays,cache_eq,Gate.rays,List.mem_filter] at hs
    exact hs.1
  have gap (s) (hs : s∈r.gap) : s∈squares := by
    simp only [r,Gate.allRays,cache_eq,Gate.rays,List.mem_filter] at hs
    exact hs.1
  change (((if may k t (baseKind i.1) then boardMask r.back else 0) &&& (~~~u) != 0)
    && (boardMask r.gap &&& u == 0))=
    ((r.back.any (fun s => !(bit u (index s))) && r.gap.all (fun s => !(bit u (index s))))
      && may k t (baseKind i.1))
  rw [freeBits u _ gap]
  split
  · next yes => simp only [emptyRay u _ back,yes,Bool.and_true]
  · next no =>
    have z : (0:BitSearch.U) &&& (~~~u)=0 := by
      apply word_ext; intro j _; simp [bit_and,bit_z]
    simp [no,z]

theorem guide_req :
    (guide cs k i t).required f = f.required k i t := by
  rw [Guide.required,guide_ignorable]
  rfl

theorem open_mask (ht : t∈squares) :
    f.occ &&& stamp t = 0 ↔ f.noPiece t=true := by
  have comm : f.occ &&& stamp t = stamp t &&& f.occ := by
    apply word_ext; intro j _; simp only [bit_and,Bool.and_comm]
  rw [comm,←beq_iff_eq,stamp,freeBits f.occ [t] (by simp [ht])]
  simp only [List.all_cons,List.all_nil,Bool.and_true]
  rfl

theorem send_eq (cont : Frame → Bool) (ht : t∈squares) :
    send cont f cs k i (guide cs k i t) (f.x.s.a-1) =
    if f.noPiece t then put cont f cs k i t (fare cs i t) else true := by
  simp only [send,guide_req,put]
  change (if f.occ &&& stamp t=0 then put cont f cs k i t (fare cs i t) else true)=_
  simp only [open_mask t f ht]
  rfl

theorem route_eq (cont : Frame → Bool) (limit : Int) :
    route cont f cs k i limit=free cont f cs k i limit := by
  simp only [route,free,itinerary_eq,courses,dest_eq,charge_eq,every_eq,List.all_map,
    Function.comp_def]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,List.all_eq_true]
  apply forall_congr'
  intro s
  apply forall_congr'
  intro mem
  rw [send_eq _ _ _ _ _ _ (List.mem_filter.mp mem).1]

theorem leap_eq (cont : Frame → Bool) :
    leap cont f cs k = advance cont f cs k := by
  simp only [leap,advance,route_eq]
  rfl
#print axioms leap_eq
end Chess.Generator.Scan.Rapid.Sprint
