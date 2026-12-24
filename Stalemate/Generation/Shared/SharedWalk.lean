import Stalemate.Generation.Traversal.TraversalWalk
namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open BitSearch.Fast
open Victim.Exec Sprint
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000

namespace Rush
-- Restrict dependencies to runtime modules. The mask facts below also
-- appear in the separate TraversalGuideEq proof module.
section
private theorem noSquare {u : BitSearch.U} {p : Mask} (h : Rep u p) : u=0 ↔ ∀ s∈squares, ¬p s := by
  constructor
  · intro zero s hs a
    have := (h _ hs).mpr a
    rw [zero,bit_z] at this;contradiction
  · intro vacant
    apply word_ext
    intro i hi
    have mem := List.mem_range.mpr hi
    have ord : bitOrder.map index = List.range 64 := by decide +kernel
    rw [←ord] at mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    have hs := (Groups.mem_bits s).mp hs
    rw [bit_z]
    exact Bool.eq_false_iff.mpr (mt (h _ hs).mp (vacant s hs))

private theorem freeBits (u : BitSearch.U) (xs : List Sq) (good : ∀ t∈xs,t∈squares) :
    (boardMask xs &&& u == 0)=xs.all (fun s => !(bit u (index s))) := by
  have rep : Rep (boardMask xs &&& u) (fun s => s∈xs ∧ bit u (index s)=true) := by
    intro s hs
    rw [bit_and,Bool.and_eq_true,boardMask_eq _ hs]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,noSquare rep,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  exact ⟨fun h s hs on => h _ (good _ hs) ⟨hs,on⟩,fun h s _ a => h s a.1 a.2⟩

private theorem emptyRay (u : BitSearch.U) (xs : List Sq) (good : ∀ t∈xs,t∈squares) :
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

private theorem guide_ignorable (u : BitSearch.U) :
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

private theorem guide_req :
    (guide cs k i t).required f = f.required k i t := by
  rw [Guide.required,guide_ignorable]
  rfl

end
abbrev Card (cs : Option Bool) (k i : Sq) := {v : Guide // v=guide cs k i v.t}

private theorem localValid (cs : Option Bool) (k i : Sq) (limit : Int)
    (v : Guide) (h : v ∈ itinerary cs k i limit) : v=guide cs k i v.t := by
  rw [itinerary_eq,Sprint.courses] at h
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
  rfl

open scoped Run

def patch (s : Chess.Generator.Cpp.State) (k i t : Sq) (charge : Nat) : Chess.Generator.Cpp.State :=
  {s with
    occ := fill s.occ t
    req := updateReq s.occ s.req k t (baseKind i.1)
    maybe := fun u => s.maybe u ∨ (u=t ∧ MayIgnore (fill s.occ t) k t (baseKind i.1))
    caps := fun u => s.caps u ∧ u≠t
    occDec := inferInstance
    reqDec := inferInstance
    capsDec := fun _ => by infer_instance
    maybeDec := fun _ => by infer_instance
    act := s.act.erase i
    w := s.w - charge
    dst := fun j => if j=i then encode i t (baseKind i.1) else s.dst j}
def State.output (s : State) (j : Sq) := if j ∈ s.act then (-1:Int) else s.dst j

@[inline] def transfer (x : Run) (k i t : Sq) (charge : Nat) : Run :=
  ⟨patch x.s k i t charge,Run.dFill _ _,Run.dUpdate _ _ _ _ _,
   fun _ => by simp only [patch]; infer_instance,
   fun _ => by simp only [patch]; infer_instance⟩

theorem transfer_eq (x : Run) (cs : Option Bool) (k i : Sq) (v : Card cs k i) :
    transfer x k i v.val.t v.val.toll=x.put cs k i v.val.t := by
  have h : v.val.toll=fare cs i v.val.t := congrArg Guide.toll v.property
  rw [h]
  rfl

def move (f : Frame) (cs : Option Bool) (k i : Sq) (v : Card cs k i) : Frame :=
  let t := v.val.t
  let occ := f.occ ||| v.val.mark
  let req := v.val.required f
  let maybe := f.maybe ||| (if v.val.ignorable occ then v.val.mark else 0)
  let caps := f.caps &&& (~~~v.val.mark)
  have hv : v.val = guide cs k i t := v.property
  ⟨transfer f.x k i t v.val.toll,occ,req,maybe,caps,
   by unfold occ; rw [hv]; exact f.add_eq t,
   by unfold req; rw [hv,guide_req]; exact f.required_eq k i t,
   by unfold maybe occ; rw [hv,guide_ignorable];exact f.added_eq k i t,
   by unfold caps; rw [hv];exact f.less_eq t⟩

theorem move_eq (f : Frame) (cs : Option Bool) (k i : Sq) (v : Card cs k i) :
    move f cs k i v=f.place cs k i v.val.t := by
  have req : v.val.required f = f.required k i v.val.t := by
    exact (congrArg (fun z : Guide => z.required f) v.property).trans (guide_req _ _ _ _ _)
  have ig (u) : v.val.ignorable u = ignoredAt u k v.val.t (baseKind i.1) :=
    (congrArg (fun z : Guide => z.ignorable u) v.property).trans (guide_ignorable _ _ _ _ _)
  have mk : v.val.mark = stamp v.val.t := congrArg Guide.mark v.property
  simp only [move,transfer_eq f.x cs k i v,Frame.place,Frame.added,Frame.add,req,ig,mk]

@[inline] def offer (cont : Frame → Bool) (f : Frame) (cs : Option Bool) (k i : Sq)
    (a : Int) (v : Card cs k i) :=
  let n := BitSearch.pop (v.val.required f)
  if n<a.toNat ∧ n+v.val.toll ≤ f.x.s.w then cont (move f cs k i v) else true

@[specialize] def cards {α : Type} (p : α → Prop) (f : ∀ a, p a → Bool) :
    (xs : List α) → (∀ a∈xs, p a) → Bool
  | [],_ => true
  | a::xs,h => f a (h a List.mem_cons_self) &&
    cards p f xs (fun b hb => h b (List.mem_cons_of_mem a hb))

@[noinline] def route (cont : Frame → Bool) (f : Frame) (cs : Option Bool) (k i : Sq)
    (a limit : Int) :=
  cards (fun v : Guide => v=guide cs k i v.t)
    (fun v h => if f.occ &&& v.mark=0 then offer cont f cs k i a ⟨v,h⟩ else true)
    (itinerary cs k i limit) (localValid cs k i limit)

@[never_extract,noinline] def oneMap (cs : Option Bool) :=
  cache fun k => Thunk.mk fun _ =>
    cache fun i => Thunk.mk fun _ => cache (guide cs k i)

def oneLibrary : Option Bool → Thunk (Box (Thunk (Box (Thunk (Box Guide)))))
  | none => ⟨fun _ => oneMap none⟩
  | some false => ⟨fun _ => oneMap (some false)⟩
  | some true => ⟨fun _ => oneMap (some true)⟩

def look (cs : Option Bool) (k i t : Sq) := ((((oneLibrary cs).get.run k).get.run i).get.run t)

theorem look_eq (cs : Option Bool) (k i t : Sq) : look cs k i t=guide cs k i t := by
  have table : (oneLibrary cs).get=oneMap cs := by rcases cs with _|(_|_) <;> rfl
  have get {α : Type} (f : Unit → α) : (Thunk.mk f).get=f () := rfl
  simp only [look,table,oneMap,cache_eq,get]

def token (cs : Option Bool) (k i t : Sq) : Card cs k i :=
  ⟨look cs k i t,by rw [look_eq]; rfl⟩

@[noinline] def fixed (cont : Frame → Bool) (f : Frame) (cs : Option Bool) (k t : Sq)
    (a limit : Int) :=
  every (fun i =>
    let v := token cs k i t
    if t≠refSquare cs i ∧ (v.val.toll:Int) ≤ limit then offer cont f cs k i a v else true) f.x.s.act

@[inline] def pass (f : Frame) (d a n : Nat) :=
  let w := f.x.s.w
  let h := f.x.s.h+a
  decide (n ≤ a ∧ n ≤ w ∧ h < 9+min a w) &&
    let cap := BitSearch.pop (f.caps &&& low)
    let tax := BitSearch.pop (f.caps &&& taxed)
    let save := min cap (BitSearch.pop (f.req &&& f.caps) + w - n)
    decide (h + f.x.s.d + cap ≤ 9 + w + save ∧ d + cap + tax ≤ 9 + 2*save)

@[inline] def leap (cont : Frame → Bool) (f : Frame) (cs : Option Bool) (k : Sq) (a n : Nat) :=
  let w := f.x.s.w
  let limit := min w (w+1-max n (f.x.s.h + a - 9))
  match Sprint.next f.req with
  | none =>
    match f.x.s.act.head? with
    | none => true
    | some i => cont (f.drop i) && Rush.route cont f cs k i a limit
  | some t =>
    if !(bit f.occ (index t)) then Rush.fixed cont f cs k t a limit
    else true

def visit (cs : Option Bool) (k : Sq) (d : Nat) (onDone : Frame → Bool) : Nat → Frame → Bool
  | 0, _ => true
  | fuel+1, f =>
    if f.x.s.act=[] ∨ f.x.s.w=0 then
      if f.req=0 then onDone f else true
    else
      let n := BitSearch.pop f.req
      let a := f.x.s.act.length
      if pass f d a n then
        Rush.leap (visit cs k d onDone fuel) f cs k a n
      else true

end Rush

@[noinline] def rushSearch (cs : Option Bool) (k : Sq) (d : Nat) (onDone : Frame → Bool)
    (fuel : Nat) (f : Frame) := Rush.visit cs k d onDone fuel f

end Chess.Generator.Scan.Rapid
