import Stalemate.Generation.Capture.CapSilence
/-! The two encodings of field 64..127 have identical wall, victim
    and charged-survivor tables, including on arbitrary untrusted input. -/
namespace Chess.Post.Fold
open Ledger Cpp Cpp.Victim Cpp.Deaths Cpp.Survivor Reconstruct Kind
noncomputable section
attribute [local irreducible] levels prices trySet

theorem hold (tg : Targets) : holder (targets tg)=holder tg := by
  funext s
  have pred : (fun a => (targets tg a).any fun t => decide (t.square=s)) =
      (fun a => (tg a).any fun t => decide (t.square=s)) := by
    funext a
    cases e : tg a <;> simp [targets,e]
  unfold holder
  rw [pred]

theorem ids (tg : Targets) : identities (targets tg)=identities tg := by
  funext s
  simp only [identities,hold]

theorem pos (tg : Targets) : position (targets tg)=board (position tg) (identities tg) := by
  simp only [position,board,identities,hold]
  congr 1
  funext s
  cases h : holder tg s with
  | none => rfl
  | some a => cases e : tg a <;> simp [targets,e]

theorem normalized (cs : Option Bool) (tg : Targets) (b : Int) :
    surface cs (position (targets tg)) (identities (targets tg)) b=
    surface cs (position tg) (identities tg) b ∧
    result cs (position (targets tg)) (identities (targets tg)) b=
    result cs (position tg) (identities tg) b := by
  rw [pos,ids,surface_eq,result_eq]
  exact ⟨rfl,rfl⟩

theorem from_origins {tg yg : Targets} (h : ∀ a ∈ origins, tg a=yg a) :
    position tg=position yg ∧ identities tg=identities yg := by
  have hfind {xs : List Sq} {f g : Sq → Bool} (same : ∀ a ∈ xs, f a=g a) :
      xs.find? f=xs.find? g := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.find?_cons,List.find?_cons,same a List.mem_cons_self,
        ih (fun t m => same _ (List.mem_cons_of_mem _ m))]
  have hholder : holder tg=holder yg := by
    funext s
    apply hfind
    intro a ha
    rw [h _ ha]
  refine ⟨?_, by funext s; simp only [identities,hholder]⟩
  simp only [position,hholder]
  congr 1
  funext s
  cases e : holder yg s with
  | none => rfl
  | some a =>
    have on : a ∈ origins := List.mem_of_find?_eq_some e
    change (tg a).map _=(yg a).map _
    rw [h _ on]

theorem swapped {i : Sq} {n : Int} (rank : i.2=1) (lo : 64≤n) (hi : n<128) :
    (decodeTarget i (n+192)).map (fun t => ⟨t.square,asRook i t.kind⟩ : Target → Target)=
    (decodeTarget i n).map (fun t => ⟨t.square,asRook i t.kind⟩ : Target → Target) := by
  have eq : decodeSq (n+192).toNat=decodeSq n.toNat := by
    apply Prod.ext <;> simp only [decodeSq] <;> omega
  have a : (n+192).toNat / 64=4 := by omega
  have b : n.toNat / 64=1 := by omega
  simp [decodeTarget,show ¬ n<0 by omega,show ¬ n+192<0 by omega,a,b,eq,asRook,rank]

variable {x row : Raw}

theorem fields (mem : x ∈ Cpp.alternatives row) :
    modeOf x=modeOf row ∧
    ∀ a ∈ origins, targets (rowTargets x) a=targets (rowTargets row) a := by
  unfold Cpp.alternatives at mem
  split at mem
  · simp at mem
    rw [mem]
    exact ⟨rfl,fun _ _ => rfl⟩
  · next i e =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨rfl,fun _ _ => rfl⟩
    have test := List.find?_some e
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
    have low := List.mem_range.mp hu
    have neq : u+8≠16 := by omega
    constructor
    · simp [modeOf,getF,Array.set!,Array.getElem?_setIfInBounds,neq]
    intro a ha
    simp only [targets,rowTargets,getF,Array.set!,Array.getElem?_setIfInBounds]
    by_cases same : u+8=index a
    · have rank : a.2=1 := by
        have small := (code_bounds ha).1
        unfold index at same
        omega
      rw [←same,if_pos rfl]
      by_cases valid : u+8<row.size
      · rw [if_pos valid,getElem!_pos row (u+8) valid,Array.getElem?_eq_getElem valid]
        simp [valid] at test
        exact swapped rank test.1 test.2
      · rw [if_neg valid]
        rw [Array.getElem?_eq_none (by omega : row.size ≤ u+8)]
    · rw [if_neg same]

theorem same (mem : x ∈ Cpp.alternatives row) :
    rowSurface x=rowSurface row ∧ rowCosts x=rowCosts row := by
  obtain ⟨mode,eq⟩ := fields mem
  obtain ⟨p,l⟩ := from_origins eq
  have vx := normalized (modeOf row) (rowTargets x) (getF row 17)
  have vy := normalized (modeOf row) (rowTargets row) (getF row 17)
  rw [p,l] at vx
  unfold rowSurface rowCosts
  rw [mode,spare_same mem]
  exact ⟨vx.1.symm.trans vy.1,vx.2.symm.trans vy.2⟩

#print axioms same
end
end Chess.Post.Fold
