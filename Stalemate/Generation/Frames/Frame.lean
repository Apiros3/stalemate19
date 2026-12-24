import Stalemate.Generation.Frames.FrameState
namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open scoped Chess.Generator.Scan.Run
open BitSearch.Fast
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000

structure Frame where
  x : Run
  occ : BitSearch.U
  req : BitSearch.U
  maybe : BitSearch.U
  caps : BitSearch.U
  ro : Rep occ x.s.occ
  rr : Rep req x.s.req
  rm : Rep maybe x.s.maybe
  rc : Rep caps x.s.caps

def wordOf (p : Mask) (d : DecidablePred p) : BitSearch.U :=
  boardMask (squares.filter fun s => @decide (p s) (d s))

theorem wordOf_eq (p : Mask) (d : DecidablePred p) : Rep (wordOf p d) p := by
  intro s hs
  rw [wordOf,boardMask_eq _ hs,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right hs

def frame (x : Run) : Frame :=
  ⟨x,wordOf _ x.occ,wordOf _ x.req,wordOf _ x.maybe,wordOf _ x.caps,
    wordOf_eq _ _,wordOf_eq _ _,wordOf_eq _ _,wordOf_eq _ _⟩

def surroundings (i t : Sq) :=
  boardMask (squares.filter fun s => decide (Nearby (baseKind i.1) t s))
def nearTable := Victim.Exec.cache fun i => Victim.Exec.cache (surroundings i)
def closeBits (i t : Sq) := (nearTable.run i).run t

theorem closeBits_eq (i t : Sq) : Rep (closeBits i t) (Nearby (baseKind i.1) t) := by
  intro s hs
  simp only [closeBits,nearTable,Victim.Exec.cache_eq,surroundings,boardMask_eq _ hs,
    List.mem_filter,decide_eq_true_eq,hs,true_and]

def escapeRay (u : BitSearch.U) (k t : Sq) :=
  let r := (Gate.allRays.run k).run t
  r.back.any (fun s => !(bit u (index s))) && r.gap.all (fun s => !(bit u (index s)))

theorem escapeRay_eq {u : BitSearch.U} {p : Mask} (h : Rep u p) (k t : Sq) :
    escapeRay u k t=true ↔ Endpoint.Screen p k t := by
  simp only [escapeRay,Gate.allRays,Victim.Exec.cache_eq,Gate.rays,Endpoint.Screen,
    Bool.and_eq_true,List.any_eq_true,List.all_eq_true,List.mem_filter,decide_eq_true_eq,
    Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨⟨s,⟨hs,e⟩,off⟩,gap⟩
    exact ⟨fun a ha l occ => gap a ⟨ha,l⟩ ((h _ ha).mpr occ),
      s,hs,e.1,e.2,fun occ => off ((h _ hs).mpr occ)⟩
  · rintro ⟨gap,s,hs,n,l,off⟩
    exact ⟨⟨s,⟨hs,n,l⟩,fun a => off ((h _ hs).mp a)⟩,
      fun a e on => gap a e.1 e.2 ((h _ e.1).mp on)⟩

local instance (a b : Sq) : Decidable (Slanted a b) := by unfold Slanted; infer_instance

def ignoredAt (u : BitSearch.U) (k t : Sq) (z : Kind) :=
  escapeRay u k t && decide (z≠queen ∧ (z=rook → Slanted k t) ∧ (z=bishop → ¬Slanted k t))

theorem ignoredAt_eq {u : BitSearch.U} {p : Mask} (h : Rep u p) (k t : Sq) (z : Kind) :
    ignoredAt u k t z=true ↔ MayIgnore p k t z := by
  rw [ignoredAt,Bool.and_eq_true,escapeRay_eq h,decide_eq_true_eq];rfl

def stamp (t : Sq) := boardMask [t]

theorem stamp_eq (t : Sq) : Rep (stamp t) (fun s => s=t) := by
  intro s hs
  rw [stamp,boardMask_eq _ hs,List.mem_singleton]

namespace Frame

variable (f : Frame)

def add (t : Sq) := f.occ ||| stamp t

theorem add_eq (t : Sq) : Rep (f.add t) (fill f.x.s.occ t) := by
  intro s hs
  rw [add,bit_or,Bool.or_eq_true,f.ro _ hs,stamp_eq t s hs];rfl

def required (k i t : Sq) :=
  (f.req &&& (~~~stamp t)) |||
    (if ignoredAt (f.add t) k t (baseKind i.1) then 0 else closeBits i t &&& (~~~f.add t))

theorem required_eq (k i t : Sq) :
    Rep (f.required k i t) (updateReq f.x.s.occ f.x.s.req k t (baseKind i.1)) := by
  intro s hs
  rw [required,bit_or,Bool.or_eq_true,bit_and,Bool.and_eq_true,bit_clear hs,stamp_eq t _ hs,f.rr _ hs]
  split
  · next yes =>
    have pos := (ignoredAt_eq (f.add_eq t) _ _ _).mp yes
    simp [updateReq,bit_z,pos]
  · next no =>
    have neg := mt (ignoredAt_eq (f.add_eq t) k t (baseKind i.1)).mpr no
    rw [bit_and,Bool.and_eq_true,bit_clear hs,f.add_eq t _ hs,closeBits_eq i t s hs]
    simp [updateReq,neg,hs]

def added (k i t : Sq) :=
  f.maybe ||| (if ignoredAt (f.add t) k t (baseKind i.1) then stamp t else 0)

theorem added_eq (k i t : Sq) :
    Rep (f.added k i t) (fun u => f.x.s.maybe u ∨ (u=t ∧ MayIgnore (fill f.x.s.occ t) k t (baseKind i.1))) := by
  intro s hs
  rw [added,bit_or,Bool.or_eq_true,f.rm _ hs]
  split
  · next yes =>
    have pos := (ignoredAt_eq (f.add_eq t) _ _ _).mp yes
    simp [stamp_eq t s hs,pos]
  · next no =>
    have neg := mt (ignoredAt_eq (f.add_eq t) k t (baseKind i.1)).mpr no
    simp [bit_z,neg]

theorem less_eq (t : Sq) : Rep (f.caps &&& (~~~stamp t)) (fun u => f.x.s.caps u ∧ u≠t) := by
  intro s hs
  rw [bit_and,Bool.and_eq_true,bit_clear hs,stamp_eq t _ hs,f.rc _ hs]

def place (cs : Option Bool) (k i t : Sq) : Frame :=
  ⟨f.x.put cs k i t,f.add t,f.required k i t,f.added k i t,f.caps &&& (~~~stamp t),
    f.add_eq t,f.required_eq k i t,f.added_eq k i t,f.less_eq t⟩

def drop (i : Sq) : Frame :=
  ⟨f.x.drop i,f.occ,f.req,f.maybe,f.caps,f.ro,f.rr,f.rm,f.rc⟩

def terminal : Run :=
  ⟨{ f.x.s with dst := (Victim.Exec.cache f.x.s.dst).run },
    readWord _ f.x.occ f.occ f.ro,readWord _ f.x.req f.req f.rr,
    readWord _ f.x.maybe f.maybe f.rm,readWord _ f.x.caps f.caps f.rc⟩
end Frame
end Chess.Generator.Scan.Rapid
