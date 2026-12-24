import Stalemate.Constructive.Lists
import Stalemate.Generation.Placement.StartMasks
namespace Chess.Generator.Cpp
open Kind Ledger PawnPath Endpoint Reconstruct Branch
noncomputable section

def promoting (q : Pos) (l : Labels) (t : Sq) := ∃ z, promotion q l t z
def extraMove (q : Pos) (l : Labels) := account (field q l) lowerPromo pawns
def lowPromotion (q : Pos) (l : Labels) (t : Sq) :=
  promoting q l t ∧ t.2<7
def missingSlot (q : Pos) (l : Labels) (i : Sq) :=
  i ∈ pawns ∧ Pawnset.compress (field q l i) = -2

variable {q : Pos} {l : Labels} {cs : Option Bool} {allDrops : Nat}
    {n : Node q} {i t u : Sq} {z : Kind}

instance decPromoting : DecidablePred (promoting q l) := fun _ => by unfold promoting; infer_instance
instance decLowPromotion : DecidablePred (lowPromotion q l) := fun _ => by unfold lowPromotion; infer_instance
instance decExistsPromoting : Decidable (∃ t, promoting q l t) :=
  decidable_of_iff (∃ t ∈ squares, promoting q l t)
    ⟨fun ⟨t,_,h⟩ => ⟨t,h⟩,fun ⟨t,z,h⟩ => ⟨t,h.1,z,h⟩⟩
instance decMissingSlot : DecidablePred (missingSlot q l) := fun _ => by unfold missingSlot; infer_instance


theorem slotOf (v : Real q l cs allDrops) (a : promotion q l t z) :
    missingSlot q l (l t).origin ∧
    lowerPromo (l t).origin (field q l (l t).origin) = if t.2<7 then 1 else 0 := by
  obtain ⟨ht,here,row,np⟩ := a
  have high : 64 ≤ encode (l t).origin t z := by have := mt (code ht row z).1.mp np; omega
  have on := (white_base (v.ok.valid.path _ _ here)).1
  have mem : (l t).origin ∈ pawns :=
    List.mem_map.mpr ⟨_,List.mem_range.mpr on,Prod.ext rfl row.symm⟩
  rw [missingSlot,encoded v.ok.valid ht here]
  simp [Pawnset.compress,mem,high,lowerPromo,Keys.dest_encode _ _ ht]

theorem Real.slot (v : Real q l cs allDrops) (hi : i ∈ pawns) (high : 64≤field q l i) :
    ∃ t z, promotion q l t z ∧ (l t).origin=i := by
  have origin : i ∈ origins := List.mem_append_right _ hi
  have row : i.2=1 := by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi; rfl
  obtain ⟨t,ht,z,here,eq,_⟩ := Keys.survivor (q:=q) (l:=l) origin
    (by rw [Keys.reading _ _ origin]; omega)
  subst i
  rw [encoded v.ok.valid ht here] at high
  exact ⟨t,z,⟨ht,here,row,fun e => by have := (code ht row z).1.mpr e; omega⟩,rfl⟩

private theorem extraZero (v : Real q l cs allDrops) {xs : List Sq}
    (sub : xs ⊆ pawns) (unpromoted : ∀ t z, promotion q l t z → (l t).origin ∉ xs) :
    account (field q l) lowerPromo xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      (fun t z p m => unpromoted t z p (List.mem_cons_of_mem _ m))
    have small : ¬64≤field q l a := by
      intro high
      obtain ⟨t,z,p,eq⟩ := v.slot (sub (by simp)) high
      exact unpromoted t z p (by simp [eq])
    change lowerPromo a (field q l a) + account (field q l) lowerPromo xs = 0
    rw [tail]; simp [lowerPromo,small]

theorem Real.noPromo (v : Real q l cs allDrops) (none : ¬∃ t, promoting q l t) :
    extraMove q l = 0 ∧ ∀ i, ¬missingSlot q l i := by
  refine ⟨extraZero v (fun _ h => h) (by intro t z p; exact (none ⟨t,z,p⟩).elim),?_⟩
  rintro i ⟨hi,slot⟩
  have high : 64≤field q l i := by
    by_cases big : 64≤field q l i
    · exact big
    obtain ⟨_,min⟩ := Pawnset.slot_properties (pc:=pawnPart i (field q l i)) (prom:=false)
      hi v.ok.valid (Nat.le_refl _) (by simp)
    rw [Pawnset.compress,if_neg big] at slot; omega
  obtain ⟨t,z,p,_⟩ := v.slot hi high
  exact none ⟨t,z,p⟩

theorem Real.promo (v : Real q l cs allDrops) (p : promotion q l t z) :
    extraMove q l = (if t.2<7 then 1 else 0) ∧
    missingSlot q l (l t).origin ∧
    reduced z ∈ [knight,rook,bishop] ∧
    encode (l t).origin t (reduced z) = field q l (l t).origin := by
  obtain ⟨slot,cost⟩ := slotOf v p
  have tail := extraZero v (xs:=pawns.erase (l t).origin) List.erase_subset (by
    intro u y e; rw [v.unique e p]
    exact (show pawns.Nodup by decide).finite_not_mem_erase)
  have eq := eraseSum (fun i => lowerPromo i (field q l i)) slot.1
  change extraMove q l = account (field q l) lowerPromo (pawns.erase (l t).origin) +
    lowerPromo (l t).origin (field q l (l t).origin) at eq
  rw [tail,cost,Nat.zero_add] at eq
  refine ⟨eq,slot,?_⟩
  rw [encoded v.ok.valid p.1 p.2.1]
  have nk := v.notKing p
  have np := p.2.2.2
  cases z <;> first | contradiction | exact ⟨by decide,by simp [encode,reduced]⟩

theorem Real.lowCount (v : Real q l cs allDrops) :
    count (lowPromotion q l) ≤ (extraMove q l : Int) := by
  by_cases existsPromo : ∃ t, promoting q l t
  · obtain ⟨t,z,p⟩ := existsPromo
    have sub : count (lowPromotion q l) ≤ count (fun a => a=t) := by
      apply count_mono; rintro u _ ⟨⟨y,e⟩,_⟩; exact v.unique e p
    rw [singleton p.1] at sub
    by_cases low : t.2<7
    · rw [(v.promo p).1,if_pos low]; exact sub
    have zero : total (fun _ => 0)=0 := by decide +kernel
    apply Int.le_trans (b:=0) _ (by omega)
    rw [←zero]; apply mono_total
    intro u _
    have no : ¬lowPromotion q l u := by
      rintro ⟨⟨_,e⟩,lo⟩; rw [v.unique e p] at lo; contradiction
    simp [flag,no]
  · have zero : total (fun _ => 0)=0 := by decide +kernel
    apply Int.le_trans (b:=0) _ (by omega)
    rw [←zero]; apply mono_total; intro u _
    have no : ¬lowPromotion q l u := fun a => existsPromo ⟨u,a.1⟩
    simp [flag,no]

theorem remainingTime (v : Real q l cs allDrops) (b : Prepared q l cs n) :
    n.spare + extraMove q l = 9 - account (field q l) pawnPart -
      trip officerDistance cs (q.royal white) (4,0) king := by
  have eq := (chargesAtRoot b v).2.2
  have sum (ids : List Sq) :
      account (field q l) pawnTime ids =
      account (field q l) pawnPart ids + account (field q l) lowerPromo ids := by
    induction ids with
    | nil => rfl
    | cons i ids ih =>
      simp only [pawnTime,account,List.map_cons,List.sum_cons] at ih ⊢; omega
  rw [sum] at eq
  rw [Pawnset.partitions]
  unfold extraMove; omega

#print axioms Real.promo
#print axioms remainingTime
end
end Chess.Generator.Cpp
