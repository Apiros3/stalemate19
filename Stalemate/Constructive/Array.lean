import Init

/-! A slice is built by extending a prefix. Index the new entries by
    their distance from the end of that prefix. -/
namespace Array
variable {α : Type u}

private theorem extract_offset {xs ys : Array α} {size start i : Nat}
    (inside : ys.size + i < (extract.loop xs size start ys).size)
    (bound : start + i < xs.size) :
    (extract.loop xs size start ys)[ys.size + i] = xs[start + i] := by
  induction size generalizing start ys i with
  | zero =>
    rw [size_extract_loop, Nat.zero_min, Nat.add_zero] at inside
    exact (Nat.not_lt_of_ge (Nat.le_add_right ..) inside).elim
  | succ size ih =>
    have h : start < xs.size := Nat.lt_of_le_of_lt (Nat.le_add_right ..) bound
    have step := extract_loop_succ (size := size) (ys := ys) h
    rw [getElem_congr_coll step]
    cases i with
    | zero =>
      rw [getElem_extract_loop_lt]
      exact getElem_push_eq
    | succ i =>
      have ix : ys.size + i.succ = (ys.push xs[start]).size + i := by
        rw [size_push, Nat.add_right_comm]; rfl
      have jx : start + i.succ = start + 1 + i := by rw [Nat.add_right_comm start 1]; rfl
      rw [getElem_congr_idx ix, getElem_congr_idx jx]
      exact ih _ _

theorem finite_getElem_extract {i : Nat} {xs : Array α} {start stop : Nat}
    (h : i < (xs.extract start stop).size) :
    (xs.extract start stop)[i] = xs[start + i]'(getElem_extract_aux h) := by
  have eq : (#[] : Array α).size + i = i := Nat.zero_add _
  have inside : (#[] : Array α).size + i < (xs.extract start stop).size := eq.symm ▸ h
  have step := extract_offset (ys := #[]) (size := min stop xs.size - start)
    (i := i) inside (getElem_extract_aux h)
  rw [getElem_congr_idx eq] at step
  exact step

end Array
