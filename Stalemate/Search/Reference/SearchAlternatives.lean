import Stalemate.Search.Reference.SearchPromotion

/-! A record with a surviving promoted queen has exactly one possible
    ambiguity in its first sixteen fields. C++ changes only the first
    qualifying promotion. All metadata therefore survives intact. -/
namespace Chess.Cpp
open Ledger Kind Reconstruct

variable {q : Pos} {l : Labels} {i : Sq} {row : Array Int}

private def rookTag (row : Array Int) (j : Nat) :=
  let x := row[j]?.getD (-1)
  decide (64 ≤ x ∧ x < 128)

private theorem changed_index (good : Valid 5 q.board l) (cap : mass 5 .labor q.board l ≤ 9)
    (sig : row.toList.take 16=signature q l) (hi : i ∈ origins) (mark : queenAt q l i=true) :
    ((List.range 8).map (·+8)).find? (rookTag row) = some (index i) := by
  cases e : List.find? _ _ with
  | none =>
    have seen : index i ∈ (List.range 8).map (·+8) := by
      refine List.mem_map.mpr ⟨i.1,List.mem_range.mpr (code_bounds hi).1,?_⟩
      simp only [index,(queen_data mark).1]; omega
    have neg := List.find?_eq_none.mp e _ seen
    exact (neg (by simpa [rookTag,raw_field sig hi] using (queen_data mark).2.1)).elim
  | some t =>
    have seen := List.mem_of_find?_eq_some e
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp seen
    have hj : (x,1) ∈ origins :=
      List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
    have eq : index (x,1)=x+8 := by unfold index; dsimp; omega
    have tag := List.find?_some e
    rw [←eq] at tag ⊢
    have same := only_one_tag good cap mark (j:=(x,1))
      (by simpa [rookTag,raw_field sig hj] using tag)
    rw [same]

theorem signature_alternative {q : Pos} {l : Labels} {row : Array Int}
    (good : Valid 5 q.board l) (cap : mass 5 .labor q.board l ≤ 9) (size : row.size=23)
    (sig : row.toList.take 16=signature q l) :
    ∃ xs ∈ alternatives row, xs.size=23 ∧ (∀ j : Nat, 16 ≤ j → xs[j]?=row[j]?) ∧
      (∀ i ∈ origins, decodeTarget i (xs[index i]?.getD (-1))=actual q l i) := by
  by_cases promoted : ∃ i ∈ origins, queenAt q l i=true
  · obtain ⟨i,hi,mark⟩ := promoted
    have h := changed_index good cap sig hi mark
    unfold rookTag at h
    have small := (code_bounds hi).2.2
    have fit : index i < row.size := by omega
    let xs := row.set! (index i) (row[index i]!+192)
    refine ⟨xs,?_,?_,?_,?_⟩
    · rw [alternatives,h]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · unfold xs
      exact (Array.size_setIfInBounds (xs:=row) (i:=index i) (a:=row[index i]!+192)).trans size
    · intro j hj
      simp [xs,Array.set!,Array.getElem?_setIfInBounds,show index i ≠ j by omega]
    · intro j hj
      rw [←decode_correct good j]
      unfold xs Array.set!
      rw [Array.getElem?_setIfInBounds]
      by_cases eq : index i=index j
      · have same := code_inj hi hj eq
        subst j
        have val := raw_field sig hi
        rw [Array.getElem?_eq_getElem fit] at val
        rw [if_pos rfl,if_pos fit,getElem!_pos row (index i) fit,Option.some.inj val]
        simp [corrected,mark]
      · have no : ¬queenAt q l j=true := by
          intro z
          exact eq (congrArg index (only_one_tag good cap mark (queen_data z).2.1).symm)
        rw [if_neg eq,raw_field sig hj]
        simp [corrected,no]
  · refine ⟨row,?_,size,fun _ _ => rfl,?_⟩
    · unfold alternatives; split <;> exact List.mem_cons_self
    · intro i hi
      have no : ¬queenAt q l i=true := fun e => promoted ⟨_,hi,e⟩
      rw [←decode_correct good i,raw_field sig hi]
      simp [corrected,no]

#print axioms signature_alternative
end Chess.Cpp
