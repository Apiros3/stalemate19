import Init

/-! Compare a range loop with the list of indices it visits. Induction on
    the number of remaining steps works for every positive stride. -/
namespace Std.Range

private def steps (r : Range) (i : Nat) := (r.stop - i + r.step - 1) / r.step

private theorem steps_done (r : Range) {i : Nat} (h : ¬ i < r.stop) : steps r i = 0 := by
  apply Nat.div_eq_of_lt
  have pos := r.step_pos
  omega

private theorem steps_next (r : Range) {i : Nat} (h : i < r.stop) :
    steps r i = steps r (i + r.step) + 1 := by
  have pos := r.step_pos
  unfold steps
  by_cases next : i + r.step < r.stop
  · have e : r.stop - i + r.step - 1 =
        r.stop - (i + r.step) + r.step - 1 + r.step := by omega
    rw [e, Nat.add_div_right _ pos]
  · have e : r.stop - i + r.step - 1 = (r.stop - i - 1) + r.step := by omega
    rw [e, Nat.add_div_right _ pos, Nat.div_eq_of_lt (show r.stop - i - 1 < r.step by omega),
      Nat.div_eq_of_lt (show r.stop - (i + r.step) + r.step - 1 < r.step by omega)]

private theorem loop [Monad m] (r : Range) (f : Nat → β → m (ForInStep β))
    (n : Nat) (b : β) (i : Nat) (hs : (i - r.start) % r.step = 0) (hl : r.start ≤ i)
    (len : steps r i = n) :
    Range.forIn'.loop r (fun j _ => f j) b i hs hl = forIn (List.range' i n r.step) b f := by
  induction n generalizing i b with
  | zero =>
    have done : ¬i < r.stop := by
      intro h
      rw [steps_next r h] at len
      exact Nat.succ_ne_zero _ len
    rw [Range.forIn'.loop, dif_neg done, List.range'_zero, List.forIn_nil]
  | succ n ih =>
    have ok : i < r.stop := by
      apply Decidable.byContradiction
      intro h
      rw [steps_done r h] at len
      exact Nat.succ_ne_zero _ len.symm
    rw [steps_next r ok] at len
    rw [Range.forIn'.loop, dif_pos ok, List.range'_succ, List.forIn_cons]
    congr 1
    funext res
    cases res with
    | done => rfl
    | yield => exact ih _ _ _ _ (Nat.succ.inj len)

theorem finite_forIn_eq_forIn_range' [Monad m] (r : Range) (init : β)
    (f : Nat → β → m (ForInStep β)) :
    forIn r init f = forIn (List.range' r.start r.size r.step) init f :=
  loop r f r.size init r.start (by simp) (Nat.le_refl _) rfl

end Std.Range
