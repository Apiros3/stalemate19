import Stalemate.Constructive.Lists
import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Shared.SharedPlan
import Stalemate.Generation.Traversal.TraversalEndEq

namespace Chess.Generator.Scan.Sprint
open Chess.Kind Ledger Endpoint Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp
open Rapid Run BitSearch.Fast
open scoped Run Geo
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000

variable {x : Run} {sub : List Sq}

namespace Indexed
theorem unique_spec (ts : List Sq) (a : Sq) :
    a∈unique ts ↔ a∈squares ∧ a∈ts := by
  induction ts with
  | nil => simp [unique]
  | cons t ts ih =>
    rw [unique]
    split
    · next yes =>
      have h : t∈squares := (mem_squares _).mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1)
      rw [List.mem_cons,List.mem_cons,ih]
      constructor
      · rintro (rfl|⟨e,m⟩)
        · exact ⟨h,.inl rfl⟩
        · exact ⟨e,.inr m⟩
      · rintro ⟨e,rfl|m⟩
        · exact .inl rfl
        · exact .inr ⟨e,m⟩
    · next no =>
      rw [List.mem_cons,ih]
      constructor
      · exact fun h => ⟨h.1,.inr h.2⟩
      · rintro ⟨e,eq|m⟩
        · subst t
          apply ih.mp
          by_cases h : a∈unique ts
          · exact h
          · exact (no (by simp [inside,(mem_squares _).mp e,h])).elim
        · exact ⟨e,m⟩

theorem unique_nodup (ts : List Sq) : (unique ts).Nodup := by
  induction ts with
  | nil => exact List.nodup_nil
  | cons t ts ih =>
    rw [unique];split
    · next yes =>
      apply List.nodup_cons.mpr
      refine ⟨?_,ih⟩
      simpa only [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem] using (Bool.and_eq_true_iff.mp yes).2
    · exact ih

theorem emission_eq (r : RushRows x) : r.shown=emitList x := by
  rw [r.ok.1]
  unfold emissions emitList
  congr 1
  apply List.filter_congr
  intro i _
  have hx : r.f.x=x := by exact (Frame.terminal_eq r.f).symm.trans ((Rapid.Sprint.terminal16_eq r.f).symm.trans r.heq.symm)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,QuickEnd.mobile_iff,hx,emitters,true_and]

private theorem threatened (t : Sq) (p : Mask) :
    (pawnOn x.s t ∧ (p (t.1+1,t.2+1) ∨ (0<t.1 ∧ p (t.1-1,t.2+1)))) ↔ threats x.s p t := by
    apply and_congr_right
    intro _
    constructor
    · rintro (on|⟨pos,on⟩)
      · exact ⟨_,on,rfl,by simp [Chess.one]⟩
      · exact ⟨_,on,rfl,by simp [Chess.one];arith⟩
    · rintro ⟨⟨a,b⟩,on,hb,eq⟩
      dsimp only at hb
      subst b
      simp [Chess.one] at eq
      rcases eq with rfl|left
      · exact .inl on
      · exact .inr ⟨by arith,by rw [show t.1-1=a by arith];exact on⟩

variable (p : RushPlan x sub)

theorem blocks_eq : p.blocks=blockList x sub := by rw [p.ok.1,p.r.ok.2.2];rfl
theorem mem_blocks (t : Sq) : t∈p.blocks ↔ block x.s sub t := by
  rw [blocks_eq, mem_blockList]

theorem mem_needs (t : Sq) : t∈p.needs ↔ t∈squares ∧ requested x.s sub t := by
  rw [p.ok.2.1,demands,unique_spec]
  simp only [List.mem_append,emission_eq,emitMem,p.r.ok.2.1,List.mem_filter,mem_endpointPawns,
    mem_blocks,decide_eq_true_eq,threatened,requested,or_assoc]

theorem count_one {α : Type} [DecidableEq α] (ts : List α) (d : ts.Nodup) (t : α) (m : t∈ts) : ts.count t=1 := by
  induction ts with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.nodup_cons] at d
    by_cases eq : a=t
    · subst a; simp [List.count_eq_zero_of_not_mem d.1]
    · have mem := (List.mem_cons.mp m).resolve_left (Ne.symm eq)
      simp [List.count_cons,eq,ih d.2 mem]

theorem perm_of_mem {α : Type} [DecidableEq α] {xs ys : List α} (h : xs.Nodup) (k : ys.Nodup)
    (e : ∀ a,a∈xs ↔ a∈ys) : xs.Perm ys := by
  apply List.finite_perm_iff_count.mpr
  intro a
  by_cases m : a∈xs
  · rw [count_one _ h _ m,count_one _ k _ ((e a).mp m)]
  · rw [List.count_eq_zero_of_not_mem m,List.count_eq_zero_of_not_mem (mt (e a).mpr m)]

theorem perm [DecidablePred (requested x.s sub)] :
    p.needs.Perm (squares.filter fun t => decide (requested x.s sub t)) := by
  have d : p.needs.Nodup := by rw [p.ok.2.1];apply unique_nodup
  apply perm_of_mem d (List.Pairwise.filter _ squares_once)
  intro a
  simp only [mem_needs,List.mem_filter,decide_eq_true_eq]

private theorem sum_perm {xs ys : List Int} (h : List.Perm xs ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp only [List.sum_cons]; arith
  | trans _ _ ih jh => exact ih.trans jh

theorem pack_word {w : BitSearch.U} {m : Mask} [DecidablePred m] (h : Rep w m) :
    w.toNat=pack m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pack,read_encode]
  by_cases hi : i<64
  · have on : decodeSq i∈squares := by rw [mem_squares];unfold decodeSq;arith
    have back : index (decodeSq i)=i := by unfold index decodeSq;arith
    have he := h _ on
    rw [back] at he
    simp only [bit,BitVec.getLsbD,UInt64.toNat_toBitVec] at he
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,hi,true_and,he]
  · have bound := Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_lt hi))
    rw [Nat.testBit_lt_two_pow bound,decide_eq_false hi,Bool.false_and]

theorem maskRep : Rep p.mask (block x.s sub) := by
  intro t ht
  rw [p.ok.2.2,boardMask_eq _ ht,mem_blocks]
theorem needRep : Rep (boardMask p.needs) (requested x.s sub) := by
  intro t ht
  rw [boardMask_eq _ ht,mem_needs,and_iff_right ht]

end Indexed
open Indexed

theorem rushFiling_eq (p : RushPlan x sub) (n : Nat) (cs : Option Bool) (u : Nat) :
    rushFiling p n cs u=x.row n cs sub u := by
  rw [rushFiling,Run.row,pack_word (maskRep p),pack_word (needRep p)]

theorem rushFeasible_eq (p : RushPlan x sub) (k : Sq) (d u : Nat) :
    rushFeasible p k d u=x.plans k sub d u := by
  have hc : (BitSearch.pop (p.mask &&& low):Int)=capD (block x.s sub) :=
    ((maskRep p).inter Rapid.lower).card
  have ht : (BitSearch.pop (p.mask &&& taxed):Int)=taxD (block x.s sub) :=
    ((maskRep p).inter taxRep).card
  have hq (full : Bool) :
      (p.needs.map (chargePin full k (fun a => a∈p.blocks))).sum =
      ((squares.filter fun t => decide (requested x.s sub t)).map (pinD full k (block x.s sub))).sum := by
    have same (m n : Mask) [dm : DecidablePred m] [dn : DecidablePred n] (e : m=n) :
        pinD full k m = pinD full k n := by
      subst n
      rw [Subsingleton.elim dm dn]
    have e : (fun a => a∈p.blocks) = block x.s sub := funext fun t => propext (mem_blocks p t)
    rw [chargePin_eq,same _ _ e]
    exact sum_perm ((perm p).map _)
  apply Bool.eq_iff_iff.mpr
  simp only [rushFeasible,Run.plans,billD,hc,ht,hq,Bool.and_eq_true,decide_eq_true_eq,
    mem_needs,mem_blocks,gap_eq,List.mem_filter,and_imp,if_true,Bool.false_eq_true,if_false,and_assoc]

#print axioms rushFiling_eq
#print axioms rushFeasible_eq
end Chess.Generator.Scan.Sprint
