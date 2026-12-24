import Stalemate.Generation.Filters.FilterCredit
namespace Chess.Post
open Ledger Endpoint Generator Generator.Cpp Cpp Kind Reconstruct PawnPath
noncomputable section

theorem holds_file (x : Nat) {r : Nat} (lo : 1≤r) :
    table (landing true) x r x = 0 := by
  induction r with
  | zero => contradiction
  | succ r ih =>
    cases r with
    | zero => simp [table]
    | succ r =>
      have low : 1≤r+1 := by omega
      have prev := ih low
      have next := Generator.rise (f:=x) (x:=x) low
      omega

theorem drop_free {x y rank : Nat} (hx : x < 8) (lo : 1≤rank) (hi : rank≤6)
    (zero : minOffers x y rank = 0) : drop true x (y,rank)=0 := by
  unfold minOffers dx at zero
  by_cases same : x=y
  · subst y; exact holds_file _ lo
  have six : rank=6 := by omega
  subst rank
  have d := diagonal (f:=x) (y:=y) (r:=5) (by decide) hx (by omega)
  rw [holds_file x (by decide : 1 ≤ 5)] at d
  have free : landing true y (5+1)=0 := rfl
  rw [free] at d
  exact Nat.eq_zero_of_le_zero d

theorem no_extra {q : Pos} {l : Labels} {cs : Option Bool} {st : GState} {sub : List Sq}
    (h : ThroughPlans q l cs st sub) (none : st.d=0) :
    drops true (signature q l)=0 := by
  have charge := h.gifts.symm.trans none
  have zero (a : Sq) (mem : a ∈ pawns) : dd a (field q l a)=0 := by
    unfold account at charge
    rw [eraseSum _ mem] at charge
    omega
  have paid (a : Sq) (ha : a ∈ Keys.active (signature q l)) :
      dropAt true a (Keys.get (signature q l) a)=0 := by
    unfold dropAt
    split
    · next yes =>
      obtain ⟨mem,live⟩ := Keys.active_iff.mp ha
      have here := Keys.ordinary_pawn h.actual.ok.valid ha (decide_eq_true yes)
      have reach := journey_pawn_travel (h.actual.ok.valid.path _ _ here)
      have hx := (code_bounds mem).1
      have tag : a ∈ pawns := List.mem_map.mpr
        ⟨_,List.mem_range.mpr hx,Prod.ext rfl yes.1.symm⟩
      have z := zero a tag
      rw [dd,←Keys.reading q l mem,if_pos ⟨live,yes.2⟩] at z
      exact drop_free hx reach.2.2.1 reach.2.2.2.1 z
    · rfl
  unfold drops
  generalize ids : Keys.active (signature q l) = xs at paid ⊢
  clear ids
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,paid a List.mem_cons_self]
    exact Nat.zero_add _ |>.trans (ih (fun a ha => paid a (List.mem_cons_of_mem _ ha)))

#print axioms no_extra
end
end Chess.Post
