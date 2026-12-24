import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Placement.PlanGuards
namespace Chess.Generator.Cpp.Cover
open Ledger Endpoint Kind Reconstruct
noncomputable section

structure Input where
  king : Sq
  friends : Mask
  pins : Mask
  caps : Mask

  friendsDec : DecidablePred friends
  pinsDec : DecidablePred pins
  capsDec : DecidablePred caps
  pinsFinite : ∀ (p : Sq → Prop), DecidablePred p → Decidable (∃ t, pins t ∧ p t)

attribute [instance] Input.friendsDec Input.pinsDec Input.capsDec

/-- An explicit finite support lets us scan pins even on a malformed row. -/
def finitePins (m : Mask) [DecidablePred m] (xs : List Sq) (bound : ∀ t, m t → t ∈ xs)
    (p : Sq → Prop) (d : DecidablePred p) : Decidable (∃ t, m t ∧ p t) :=
  decidable_of_iff (∃ t ∈ xs, m t ∧ p t)
    ⟨fun ⟨t,_,h⟩ => ⟨t,h⟩,fun ⟨t,h⟩ => ⟨t,bound t h.1,h⟩⟩

private theorem request_support (s : State) (sub : List Sq) (t : Sq)
    (h : requested s sub t) : t ∈ endsFor s ++ sub := by
  rcases h with ((⟨i,h,_⟩|⟨z,i,h,_⟩)|hs|ht)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,h.1,h.2.2⟩)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,h.1,h.2.2⟩)
  · exact List.mem_append_right _ hs
  · exact List.mem_append_left _ (pawn_end ht.1)


def input (k : Sq) (s : State) (sub : List Sq) : Input :=
  ⟨k,s.occ,requested s sub,block s sub,inferInstance,inferInstance,inferInstance,
    finitePins _ _ (request_support s sub)⟩

def Input.obs (i : Input) (t : Sq) := decide ((i.friends t ∨ i.caps t) ∧ t≠i.king)
def Input.escape (i : Input) (u : Sq) :=
  u ∈ squares ∧ u ≠ i.king ∧ Near i.king u ∧ ¬i.friends u
def Input.ray (i : Input) (t a : Sq) :=
  line i.king t a ∧ ¬i.friends a ∧
  ∀ u ∈ squares, between a i.king u=true → between u i.king t=true → i.obs u=false
def Input.shared (i : Input) (t a : Sq) := i.ray t a ∧ i.caps a
def Input.single (i : Input) (a : Sq) := i.caps a ∧ ¬∃ t, i.pins t ∧ i.ray t a
def Input.align (i : Input) (t : Sq) (z : Kind) :=
  z=queen ∨ (if diag i.king t then z=bishop else z=rook)
def Input.attack (i : Input) (a : Sq) (z : Kind) (t : Sq) :=
  attacks (maskBoard i.obs) black z a t=true
def Input.raw (i : Input) (a : Sq) :=
  ∃ t ∈ squares, t≠i.king ∧ Near i.king t ∧ ∃ z, attacks (fun _ => none) black z a t=true
def Input.free (i : Input) (a : Sq) :=
  ¬i.friends a ∧ ¬i.caps a ∧ ¬Hidden i.king i.pins a ∧ i.raw a

section
variable (i : Input) (a t : Sq) (z : Kind)
instance decLine (k : Sq) : Decidable (line k t a) := by unfold line; infer_instance
instance decEscape : DecidablePred i.escape := fun _ => by unfold Input.escape; infer_instance
instance decRay : DecidablePred (i.ray t) := fun _ => by unfold Input.ray; infer_instance
instance decShared : DecidablePred (i.shared t) := fun _ => by unfold Input.shared; infer_instance
instance decSingle : Decidable (i.single a) := by
  letI := i.pinsFinite (fun t => i.ray t a) (fun _ => inferInstance)
  unfold Input.single
  infer_instance
instance decHidden : Decidable (Hidden i.king i.pins a) :=
  i.pinsFinite (fun t => between t i.king a=true) inferInstance
instance decAlign : Decidable (i.align t z) := by unfold Input.align; split <;> infer_instance
instance decAttack : Decidable (i.attack a z t) := by unfold Input.attack; infer_instance
instance decRaw : Decidable (i.raw a) := by unfold Input.raw; infer_instance
instance decFree : DecidablePred i.free := fun _ => by unfold Input.free; infer_instance
instance decUnscreenable (k : Sq) : Decidable (Unscreenable z a k) := by
  unfold Unscreenable; infer_instance
end


structure Valid (i : Input) (q : Pos) : Prop where
  terminal : Terminal q
  king : i.king = q.royal white
  friends : ∀ t ∈ squares, i.friends t ↔ Friendly q t
  caps : ValidCaps q i.caps
  pins : ∀ t, i.pins t → t ∈ squares ∧ Friendly q t ∧ ∃ a, AbsolutePin q t a

variable {q : Pos} {l : Labels} {cs : Option Bool} {s : State}
    {k t u a b : Sq} {sub : List Sq} {i : Input} {z : Kind}

theorem atCall (h : ThroughPlans q l cs s sub) :
    Valid (input (q.royal white) s sub) q := by
  obtain ⟨_,f⟩ := h.ready.witness
  exact ⟨h.actual.mate,rfl,fun _ ht => ⟨f.partialOcc _,h.ready.all _ ht⟩,h.enemies,
    fun t e => ⟨(h.asked e).1,(h.asked e).2,h.pins t e⟩⟩

theorem Valid.thinner (v : Valid i q) : ObstacleMask q i.obs := by
  intro x hx e
  unfold Input.obs at e
  obtain ⟨occ,ne⟩ := of_decide_eq_true e
  rw [v.king] at ne
  refine ⟨ne,?_⟩
  rcases occ with friend|foe
  · obtain ⟨_,here⟩ := (v.friends _ hx).mp friend; rw [here]; simp
  · obtain ⟨_,_,_,here⟩ := v.caps _ foe; rw [here]; simp

private theorem inside_screen {s a k v : Sq} (seg : between a k s = true)
    (line : between s k v = true) : between a k v = true ∧ v ≠ s := by
  have ne : v ≠ s := by
    intro eq
    subst v
    simp only [between,mid,decide_eq_true_eq] at line
    arith
  refine ⟨?_,ne⟩
  simp only [between,mid,decide_eq_true_eq] at seg line ⊢
  rcases seg with g|g|g|g
  · left; rcases line with h|h|h|h <;> arith
  · right; left; rcases line with h|h|h|h <;> arith
  · right; right; left; rcases line with h|h|h|h <;> arith
  · right; right; right; rcases line with h|h|h|h <;> arith

theorem Valid.enemy (v : Valid i q) (ha : a ∈ squares) (e : Enemy q a) :
    ¬i.friends a ∧ a ≠ i.king ∧ ¬Hidden i.king i.pins a := by
  obtain ⟨_,here⟩ := e
  refine ⟨?_,?_,?_⟩
  · intro seat; obtain ⟨_,piece⟩ := (v.friends _ ha).mp seat
    rw [here] at piece; simp [black,white] at piece
  · intro eq; rw [eq,v.king,v.terminal.royals] at here; simp [black,white] at here
  · rintro ⟨y,req,midway⟩
    obtain ⟨_,_,x,pin⟩ := v.pins y req
    rw [v.king,←v.terminal.whiteTurn] at midway
    obtain ⟨line,ne⟩ := inside_screen pin.2.2.1 midway
    rw [pin.2.2.2 _ ha line ne] at here
    contradiction

theorem Valid.source (v : Valid i q) (pt : AbsolutePin q t a) :
    i.ray t a ∧ ∃ z, q.board a=some (black,z) ∧ i.align t z := by
  obtain ⟨z,here,slide,whereAt,rookLine,bishopLine⟩ := real_source v.terminal pt
  have openRay := (v.terminal.mob_pin pt)
  obtain ⟨_,_,_,_,_,works⟩ := openRay
  refine ⟨⟨by rw [v.king]; exact whereAt,(v.enemy pt.1 ⟨_,here⟩).1,?_⟩,z,here,?_⟩
  · intro u hu mid farther
    rw [v.king] at mid
    have ne : u≠t := by
      rintro rfl
      simp only [between,Chess.mid,decide_eq_true_eq] at farther
      arith
    exact (works _ v.thinner).1 _ hu mid ne
  · unfold Input.align; rw [v.king]
    rcases slide with rfl|rfl|rfl
    · simp [rookLine rfl]
    · simp [bishopLine rfl]
    · exact .inl rfl
private theorem ray_order {i j : Sq} (hi : between k a i=true) (hj : between k a j=true)
    (ne : i≠j) : between k j i=true ∨ between k i j=true := by
  have diff : ¬ (i.1=j.1 ∧ i.2=j.2) := fun h => ne (Prod.ext h.1 h.2)
  simp only [between,decide_eq_true_eq,mid] at hi hj ⊢
  rcases hi with t|t|t|t <;> rcases hj with v|v|v|v
  all_goals try (exfalso; arith)
  · by_cases w : mid k.2 j.2 i.2
    · left; left; unfold mid at w; arith
    · right; left; unfold mid at w; arith
  · by_cases w : mid k.1 j.1 i.1
    · left; right; left; unfold mid at w; arith
    · right; right; left; unfold mid at w; arith
  · by_cases w : mid k.1 j.1 i.1
    · left; right; right; left; unfold mid at w; arith
    · right; right; right; left; unfold mid at w; arith
  · by_cases w : mid k.1 j.1 i.1
    · left; right; right; right; unfold mid at w; arith
    · right; right; right; right; unfold mid at w; arith

private theorem reverse_line (h : between a k t=true) : between k a t=true := by
  simp only [between,mid,decide_eq_true_eq] at h ⊢
  rcases h with e|e|e|e
  · left; arith
  · right; left; arith
  · right; right; left; arith
  · right; right; right; arith

theorem Valid.raysApart (v : Valid i q) (ht : i.pins t) (hu : i.pins u)
    (x : i.ray t a) (y : i.ray u a) : t=u := by
  by_cases same : t=u
  · exact same
  have flag (u : Sq) (r : i.pins u) (a : i.ray u a) : i.obs u=true := by
    obtain ⟨on,here,_⟩ := v.pins _ r
    have free : u≠i.king := by
      intro eq
      have seg := a.1.2; rw [eq] at seg
      simp only [between,mid,decide_eq_true_eq] at seg; arith
    exact decide_eq_true ⟨.inl ((v.friends u on).mpr here),free⟩
  rcases ray_order (reverse_line x.1.2) (reverse_line y.1.2) same with d|d
  · exact (Bool.noConfusion ((flag u hu y).symm.trans
      (x.2.2 u (v.pins _ hu).1 y.1.2 (reverse_line d))))
  · exact (Bool.noConfusion ((flag t ht x).symm.trans
      (y.2.2 t (v.pins _ ht).1 x.1.2 (reverse_line d))))

private theorem sameSide (x : between a k t=true) (y : between b k t=true)
    (ne : a≠b) : between a k b=true ∨ between b k a=true := by
  have diff : ¬(a.1=b.1 ∧ a.2=b.2) := fun e => ne (Prod.ext e.1 e.2)
  simp only [between,mid,decide_eq_true_eq] at x y ⊢
  rcases x with x|x|x|x <;> rcases y with y|y|y|y
  all_goals try (exfalso; arith)
  · by_cases c : mid a.2 k.2 b.2
    · left; left; unfold mid at c; arith
    · right; left; unfold mid at c; arith
  · by_cases c : mid a.1 k.1 b.1
    · left; right; left; unfold mid at c; arith
    · right; right; left; unfold mid at c; arith
  · by_cases c : mid a.1 k.1 b.1
    · left; right; right; left; unfold mid at c; arith
    · right; right; right; left; unfold mid at c; arith
  · by_cases c : mid a.1 k.1 b.1
    · left; right; right; right; unfold mid at c; arith
    · right; right; right; right; unfold mid at c; arith

theorem Valid.sharedOnce (v : Valid i q) (x : i.shared t a) (y : i.shared t b) : a=b := by
  by_cases eq : a=b
  · exact eq
  have lit (u : Sq) (cap : i.caps u) : i.obs u=true :=
    decide_eq_true ⟨.inr cap,(v.enemy (v.caps _ cap).1 (v.caps _ cap).2.2).2.1⟩
  rcases sameSide x.1.1.2 y.1.1.2 eq with d|d
  · exact Bool.noConfusion ((lit b y.2).symm.trans
      (x.1.2.2 b y.1.1.1 d y.1.1.2))
  · exact Bool.noConfusion ((lit a x.2).symm.trans
      (y.1.2.2 a x.1.1.1 d x.1.1.2))

#print axioms Valid.sharedOnce
#print axioms Valid.raysApart
end
end Chess.Generator.Cpp.Cover
