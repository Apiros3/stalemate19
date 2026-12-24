import Stalemate.Search.Victims.DeathResult

/-! A non-home landing costs at least one victim move. This lower
    bound is valid for every mask, even if the mask never occurs in play. -/
namespace Chess.Cpp.Victim
open Ledger Deaths Survivor
noncomputable section
attribute [local irreducible] levels

variable {cs : Option Bool} {tg : Targets} {extra : Sq → Bool} {a s : Sq}
    {q : Pos} {l : Labels} {spare home fuel e room : Nat} {trial : Nat → Nat → Bool}

theorem not_home (ha : a ∈ origins) (high : 2 ≤ s.2) :
    s≠refSquare cs a := by
  intro eq
  have row := (birth_row ha).2
  have r : (refSquare cs a).2 ≤ 1 := by
    rcases cs with _|(_|_) <;> simp only [refSquare] <;>
      repeat' first | arith | split | decide
  rw [eq] at high
  arith

theorem away_pos (ha : a ∈ origins) (high : 2 ≤ s.2) :
    1 ≤ column (grid cs tg extra) room a s := by
  have ne := not_home (cs:=cs) ha high
  have ne' : s≠refSquare (grid cs tg extra).mode a := ne
  have pos : (grid cs tg extra).reach a s ≠ 0 := fun zero => ne (zero_reach ha zero)
  unfold column
  rw [if_neg ne']
  repeat' first | arith | split | decide

theorem write_pos {ids : List Sq} (sub : ids ⊆ origins) (high : 2 ≤ s.2)
    {c : Nat} (pos : 1 ≤ c) : 1 ≤ write (grid cs tg extra) room tg s ids c := by
  induction ids generalizing c with
  | nil => exact pos
  | cons i ids ih =>
    have hi := sub List.mem_cons_self
    have tail : ids ⊆ origins := fun _ mem => sub (List.mem_cons_of_mem _ mem)
    rw [write]
    split
    · exact ih tail (Nat.le_min.mpr ⟨pos,away_pos hi high⟩)
    · exact ih tail pos

theorem one_pos {c : Costs} (high : 2 ≤ s.2) (pos : 1 ≤ c.atSq s) :
    1 ≤ (one cs tg trial spare e c).atSq s := by
  unfold one
  split
  · dsimp only
    split
    · exact write_pos (fun _ h => h) high pos
    · exact pos
  · exact pos

theorem sweep_pos {c : Costs} (high : 2 ≤ s.2) (pos : 1 ≤ c.atSq s) :
    1 ≤ (sweep cs tg trial spare home fuel e c).atSq s := by
  induction fuel generalizing e c with
  | zero => exact pos
  | succ n ih =>
    rw [sweep]
    split
    · exact one_pos high pos
    · dsimp only; split
      · exact one_pos high pos
      · exact ih (one_pos high pos)

theorem result_pos {w : Int} (high : 2 ≤ s.2) :
    1 ≤ (result cs q l w).atSq s := by
  unfold result
  split
  · exact Nat.le_of_lt (by decide : 1 < 99)
  · exact sweep_pos high (show 1 ≤ empty.atSq s by exact (by decide : 1 ≤ 99))

#print axioms result_pos
end
end Chess.Cpp.Victim
