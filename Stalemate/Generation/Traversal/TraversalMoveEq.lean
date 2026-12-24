import Stalemate.Generation.Traversal.TraversalMoves
import Stalemate.Generation.Frames.FrameAll

namespace Chess.Generator.Scan.Rapid.Sprint
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open BitSearch.Fast
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

variable (cont : Frame → Bool) (f : Frame) (cs : Option Bool) (k : Sq)

private theorem try_move (cond : Prop) [Decidable cond] (z : Frame) :
    (if cond then [z] else []).all cont=true ↔ (cond → cont z=true) := by
  by_cases h : cond <;> simp [h]

private theorem iftrue (cond : Prop) [Decidable cond] (s : Bool) :
    (if cond then s else true)=true ↔ (cond → s=true) := by
  by_cases h : cond <;> simp [h]

private theorem pick_move (cond cond' : Prop) [Decidable cond] [Decidable cond'] (z : Frame) :
    (if cond then if cond' then [z] else [] else []).all cont=true ↔
    (cond → cond' → cont z=true) := by
  by_cases h : cond <;> simp only [h,if_true,if_false,List.all_nil,true_implies,false_implies,
    try_move,eq_self]

private theorem joined (cond cond' : Prop) [Decidable cond] [Decidable cond'] (z : Frame) :
    (∀ x∈(if cond then if cond' then [z] else [] else []), cont x=true) ↔
    (cond → cond' → cont z=true) := (List.all_eq_true.symm.trans (pick_move cont _ _ _))

theorem advance_eq :
    advance cont f cs k=(f.branches cs k).all cont := by
  apply Bool.eq_iff_iff.mpr
  rw [advance,Frame.branches,next_eq]
  cases p : f.first with
  | none =>
    cases e : f.x.s.act with
    | nil => simp
    | cons i tail =>
      by_cases neg : f.slack<0
      · simp [neg]
      simp only [List.all_flatMap]
      simp only [neg,if_false,List.head?_cons,Option.toList_some,
        List.map_cons,List.map_nil,List.all_append,List.all_cons,List.all_nil,Bool.and_true,
        Bool.and_eq_true,eq_self,if_true,free,dest_eq,outlay,every_eq,
        List.mem_filter,decide_eq_true_eq,Option.some.injEq,
        reduceCtorEq,true_and,or_false,iftrue,put,charge_eq]
      simp only [List.all_flatMap,pick_move]
      simp only [List.all_eq_true,List.mem_filter,decide_eq_true_eq,iftrue,pick_move]
      simp only [joined]
      apply and_congr_right
      intro _
      constructor
      · rintro h _ _ t ht ⟨rfl,free,off,price⟩
        exact h t ⟨ht,off,price⟩ free
      · rintro h t ⟨ht,off,price⟩ free
        exact h i List.mem_cons_self t ht ⟨rfl,free,off,price⟩
  | some t =>
    by_cases neg : f.slack<0
    · simp [neg]
    simp only [List.all_flatMap]
    simp only [neg,if_false,reduceCtorEq,List.nil_append,
      every_eq,iftrue,single,put,charge_eq,Option.some.injEq,
      false_and,false_or]
    simp only [List.all_flatMap,pick_move]
    simp only [List.all_eq_true,iftrue,pick_move]
    simp only [joined]
    constructor
    · rintro h i hi _ _ ⟨rfl,free,off,price⟩
      exact h free i hi ⟨off,price⟩
    · rintro h free i hi ⟨off,price⟩
      have ht : t∈squares := (Groups.mem_bits t).mp (List.mem_of_find?_eq_some p)
      exact h i hi t ht ⟨rfl,free,off,price⟩
end Chess.Generator.Scan.Rapid.Sprint
