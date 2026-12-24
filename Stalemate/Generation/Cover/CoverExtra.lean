import Stalemate.Generation.Cover.CoverFast
namespace Chess.Generator.Cpp.Cover
open Ledger Endpoint Kind Reconstruct
noncomputable section

inductive ExtraNeed (i : Input) : Mask → Int → Prop where
  | clear {m : Mask} {b : Int} (ok : 0≤b) (done : ∀ t, ¬m t) : ExtraNeed i m b
  | step {m : Mask} {b : Int} {t : Sq} {op : Op} (first : ∃ d : DecidablePred m, @firstBit m d=some t)
      (legal : minimalExtra i op) (hit : op.hits t) (positive : 0<op.delta)
      (fits : op.delta≤b) (tail : ExtraNeed i (removes m op.hits) (b-op.delta)) :
      ExtraNeed i m b

inductive Fast (i : Input) : List Group → Mask → Int → Prop where
  | extras {m : Mask} {b : Int} (ok : ExtraNeed i m b) : Fast i [] m b
  | step {m : Mask} {b : Int} {g : Group} {gs : List Group} {x : Candidate}
      (chosen : x ∈ g.entries) (fits : x.op.delta-g.floor ≤ b)
      (tail : Fast i gs (removes m x.op.hits) (b-(x.op.delta-g.floor))) : Fast i (g::gs) m b

variable {i : Input} {m n rem : Mask} {x : Op} {b c : Int} {j : Job}
  {js : List Job} {g : Group} {gs : List Group}

theorem Pool.extra [DecidablePred n] (p : Pool i m b)
    (target : ∀ t, n t → m t ∧ i.escape t ∧ ¬noCharge i t) : ExtraNeed i n b := by
  obtain ⟨xs,cost,options,covers⟩ := p.funded
  have pos (xs : List Op) (all : ∀ x ∈ xs, optional i x) : 0≤sumCost xs := by
    induction xs with
    | nil => exact Int.le_refl _
    | cons x xs ih =>
      have tail := ih (fun _ h => all _ (List.mem_cons_of_mem _ h))
      obtain ⟨_,_,_,_,_,eq⟩ := all x (by simp)
      change 0 ≤ x.delta + sumCost xs
      rw [eq]; dsimp; arith
  have useful : ∀ t, n t → projects xs t := fun t e => covers _ (target t e).1
  have keep : ∀ t, n t → i.escape t ∧ ¬noCharge i t := fun t e => (target t e).2
  clear p target covers
  suffices gen : ∀ fuel, xs.length≤fuel → ExtraNeed i n b from gen _ (Nat.le_refl _)
  intro fuel
  induction fuel generalizing n b xs with
  | zero =>
    intro bound
    have nil := List.length_eq_zero_iff.mp (show xs.length=0 by arith)
    subst xs; refine .clear cost ?_
    intro t ht; obtain ⟨_,bad,_⟩ := useful t ht; contradiction
  | succ fuel ih =>
    intro bound
    cases e : firstBit n with
    | none =>
      refine .clear (Int.le_trans (pos _ options) cost) ?_
      intro t ht
      have on := (mem_squares _).mp (keep _ ht).1.1
      have mem : t ∈ Branch.bitOrder := List.mem_flatMap.mpr
        ⟨t.2,List.mem_range.mpr on.2,List.mem_map.mpr ⟨t.1,List.mem_range.mpr on.1,rfl⟩⟩
      exact List.find?_eq_none.mp e t mem (decide_eq_true ht)
    | some t =>
      have ht : n t := of_decide_eq_true (List.find?_some (l:=Branch.bitOrder)
        (p:=fun u => decide (n u)) e)
      obtain ⟨a,mem,hit⟩ := useful t ht
      obtain ⟨cheap,low,le,same⟩ := cheapExtra (options a mem)
      have pay : cheap.hits t := (same t (keep _ ht).1).mp hit
      have positive : 0<cheap.delta := by
        have nz : cheap.delta≠0 := fun free => (keep t ht).2 ⟨cheap,low.1,free,pay⟩
        obtain ⟨_,_,_,_,_,eq⟩ := low.1
        rw [eq] at nz ⊢; dsimp at nz ⊢; arith
      obtain ⟨ys,zs,eq⟩ := List.append_of_mem mem
      subst xs
      have tail : ∀ x ∈ ys++zs, optional i x := by
        intro x hx; apply options; simp at hx ⊢; rcases hx with h|h <;> simp [h]
      have nonneg := pos _ tail
      have sum (l r : List Op) : sumCost (l++r) = sumCost l + sumCost r := by
        induction l with
        | nil => simp [sumCost]
        | cons _ _ h =>
          simp only [sumCost,List.cons_append,List.map_cons,List.sum_cons] at h ⊢; arith
      rw [sum] at cost nonneg
      change sumCost ys + (a.delta + sumCost zs) ≤ b at cost
      obtain ⟨see⟩ := optional.readable low.1
      refine .step ⟨inferInstance,e⟩ low pay positive (by arith) (ih (xs:=ys++zs) ?_ tail ?_ ?_ ?_)
      · rw [sum]; arith
      · rintro u ⟨want,miss⟩
        obtain ⟨x,hx,reach⟩ := useful u want
        refine ⟨x,?_,reach⟩
        simp at hx ⊢
        rcases hx with h|eq|h
        · exact .inl h
        · subst x; exact (miss ((same _ (keep _ want).1).mp reach)).elim
        · exact .inr h
      · exact fun _ h => keep _ h.1
      · simp at bound ⊢; arith

theorem Select.fast [DecidablePred n] (ok : Select i gs m b)
    (target : ∀ t, n t → m t ∧ i.escape t ∧ ¬noCharge i t) : Fast i gs n b := by
  induction ok generalizing n with
  | endGroups pool => exact .extras (pool.extra target)
  | use choice fits tail ih =>
    refine .step choice fits (ih ?_)
    rintro t ⟨h,no⟩
    exact ⟨⟨(target t h).1,no⟩,(target t h).2⟩

theorem fundedLayout (cover : canCover i b)
    (layout : Layout i (jobs i) (b-total (advance i)) gs c rem) :
    0 ≤ c ∧ Fast i gs (removes (removes i.escape rem) (noCharge i)) c := by
  obtain ⟨nonneg,select⟩ := cover.2.optimized layout (Int.le_refl _)
  simp only [Int.sub_self,Int.sub_zero] at nonneg select
  obtain ⟨readable⟩ := layout.readable
  exact ⟨nonneg,select.fast (fun _ h => ⟨h.1,h.1.1,h.2⟩)⟩

#print axioms fundedLayout
end
end Chess.Generator.Cpp.Cover
