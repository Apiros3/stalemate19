import Stalemate.Search.Victims.DeathView

/-! trySet uses only the origin, moving flag and White occupancy of
    retained identities. A mask can only shrink during this scan. -/
namespace Chess.Cpp.Victim
open Ledger Deaths Survivor Reconstruct Kind
open scoped Deaths.FiniteTests
noncomputable section
attribute [local irreducible] levels prices

variable {tg : Targets} {p q : Pos} {l out : Labels} {s a : Sq}
  {z : Kind} {d : Deaths.Table} {r w : Residual} {extra : Sq → Bool}

theorem Same.initial (v : Same p l q out) (d : Deaths.Table) (tg : Targets)
    (ex : Sq → Bool) (left : Nat) :
    initialMask d tg ex p l left=initialMask d tg ex q out left := by
  unfold initialMask
  congr 1
  funext x
  by_cases whiteHere : ∃ k, p.board x=some (white,k)
  · obtain ⟨k,occ⟩ := whiteHere
    rw [occ,(v.board _ _).mp occ,v.origin _ _ occ]
  · have other : ¬∃ k, q.board x=some (white,k) := by
      rintro ⟨k,o⟩; exact whiteHere ⟨k,(v.board _ _).mpr o⟩
    cases h : p.board x with
    | none =>
      cases g : q.board x with
      | none => rfl
      | some y =>
        rcases y with ⟨c,k⟩
        cases c
        · rfl
        · exact False.elim (other ⟨_,g⟩)
    | some y =>
      rcases y with ⟨c,k⟩
      cases c
      · cases g : q.board x with
        | none => rfl
        | some y =>
          rcases y with ⟨c,j⟩
          cases c
          · rfl
          · exact False.elim (other ⟨_,g⟩)
      · exact False.elim (whiteHere ⟨_,h⟩)

structure Agree (d : Deaths.Table) (p : Pos) (l : Labels) (q : Pos) (out : Labels)
    (r : Residual) : Prop where
  board : ∀ s z, p.board s=some (white,z) ↔ q.board s=some (white,z)
  id : ∀ s, r.keep s=true → (l s).origin=(out s).origin
  bit : ∀ s, r.keep s=true → (Active d l s ↔ Active d out s)

theorem marked_id (d : Deaths.Table) (ex : Sq → Bool) (q : Pos)
    (l : Labels) (r : Residual) (s : Sq) :
    (Survivor.mark d ex q l r s).origin=(l s).origin := by
  unfold Survivor.mark; dsimp only; split <;> rfl

theorem Same.initAgree (v : Same p l q out) (good : Valid 5 q.board out) (d : Deaths.Table)
    (tg : Targets) (ex : Sq → Bool) (left : Nat) :
    let x := initialMask d tg ex p l left
    Agree d p (Survivor.mark d ex p l x) q (Survivor.mark d ex q out x) x := by
  intro x
  have marked (s : Sq) (hs : x.keep s=true) : ∃ k, Held x p s k := by
    cases e : p.board s with
    | none => simp [x,initialMask,e] at hs
    | some y =>
      obtain ⟨c,k⟩ := y
      have col : c=white := by
        have tmp := hs
        simp [x,initialMask,e] at tmp
        exact tmp.1
      subst c
      have on : s ∈ squares := by
        exact played_square (good.path _ _ ((v.board _ _).mp e))
      exact ⟨k,on,hs,e⟩
  constructor
  · exact v.board
  · intro t ht
    obtain ⟨k,_,_,occ⟩ := marked t ht
    rw [marked_id,marked_id,v.origin _ _ occ]
  · intro t ht
    obtain ⟨k,on,_,occ⟩ := marked t ht
    have first : Held x p t k := ⟨on,ht,occ⟩
    have second : Held x q t k := ⟨on,ht,(v.board _ _).mp occ⟩
    rw [moving_bit first,moving_bit second,v.origin _ _ occ]

theorem Agree.shrink (v : Agree d p l q out r) (le : ∀ s, w.keep s=true → r.keep s=true) :
    Agree d p l q out w :=
  ⟨v.board,fun t h => v.id _ (le t h),fun t h => v.bit _ (le t h)⟩

theorem Agree.held (v : Agree d p l q out r) (s : Sq) (z : Kind) :
    Held r p s z ↔ Held r q s z := by
  rw [Held,Held,v.board]

theorem Agree.next (v : Agree d p l q out r) (x : Sq) (z : Kind) (t : Sq) :
    Predecessor d r p x z t ↔ Predecessor d r q x z t := by
  simp only [Predecessor,NoMan,v.held]

theorem Agree.outstanding (v : Agree d p l q out r) :
    Outstanding d r p l ↔ Outstanding d r q out := by
  unfold Outstanding
  constructor
  · rintro (pending|⟨t,k,h,on⟩)
    · exact .inl pending
    · exact .inr ⟨t,k,(v.held _ _).mp h,(v.bit _ h.2.1).mp on⟩
  · rintro (pending|⟨t,k,h,on⟩)
    · exact .inl pending
    · exact .inr ⟨t,k,(v.held _ _).mpr h,(v.bit _ h.2.1).mpr on⟩

theorem Agree.canRemove (v : Agree d p l q out r) (x : Sq) :
    CanRemove d p l r x ↔ CanRemove d q out r x := by
  by_cases yes : r.keep x=true
  · simp only [CanRemove,v.held,v.bit _ yes,v.id _ yes,v.next]
  · simp [CanRemove,Held,yes]

theorem Agree.canCastle (v : Agree d p l q out r) :
    PeelCastle d r p l ↔ PeelCastle d r q out := by
  constructor
  · rintro ⟨pending,legal⟩
    refine ⟨pending,?_⟩
    intro t k h
    rw [← v.id _ h.2.1,← v.bit _ h.2.1]
    exact legal t k ((v.held _ _).mpr h)
  · rintro ⟨pending,legal⟩
    refine ⟨pending,?_⟩
    intro t k h
    rw [v.id _ h.2.1,v.bit _ h.2.1]
    exact legal t k ((v.held _ _).mp h)

theorem Agree.before (v : Agree d p l q out r) :
    prepare d p l r=prepare d q out r ∧ Agree d p l q out (prepare d p l r) := by
  have equal : stripPair r d l=stripPair r d out := by
    unfold stripPair
    congr 1
    funext x
    cases hit : r.keep x
    · rfl
    · rw [v.id _ hit]
  simp only [prepare,v.canCastle,equal]
  split
  · exact ⟨trivial,v.shrink (fun _ h => ((Bool.and_eq_true ..).mp h).1)⟩
  · exact ⟨trivial,v⟩

theorem Agree.scanned (v : Agree d p l q out r) (order : List Sq) :
    scan d p l order r=scan d q out order r ∧ Agree d p l q out (scan d p l order r) := by
  induction order generalizing r with
  | nil => exact ⟨rfl,v⟩
  | cons a xs ih =>
    simp only [Deaths.scan,v.canRemove]
    split
    · exact ih (v.shrink (fun _ h => ((Bool.and_eq_true ..).mp h).1))
    · exact ih v

theorem Agree.trySet_eq (v : Agree d p l q out r) (order : List Sq) (fuel : Nat) :
    trySet d p l order fuel r=trySet d q out order fuel r := by
  induction fuel generalizing r with
  | zero => simp only [trySet,v.outstanding]
  | succ n ih =>
    obtain ⟨pre,v₁⟩ := v.before
    obtain ⟨post,v₂⟩ := v₁.scanned order
    simp only [trySet,← pre,← post,v₂.outstanding]
    split
    · rfl
    · split
      · rfl
      · exact ih v₂

#print axioms Agree.trySet_eq
end
end Chess.Cpp.Victim
