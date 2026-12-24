import Init

/-! Choice-free finite list facts. The erase proofs split using the Boolean
    comparison provided by the list operation itself. -/
namespace List

variable {α : Type u}

theorem finite_eq_nil_iff_forall_not_mem {l : List α} :
    l = [] ↔ ∀ x, x ∉ l := by
  constructor
  · rintro rfl x hx
    cases hx
  · intro h
    cases l with
    | nil => rfl
    | cons x xs => exact (h x mem_cons_self).elim

theorem finite_filter_eq_nil_iff {p : α → Bool} {l : List α} :
    l.filter p = [] ↔ ∀ x ∈ l, ¬p x = true := by
  rw [finite_eq_nil_iff_forall_not_mem]
  exact ⟨fun h x hx ok => h x (mem_filter.mpr ⟨hx, ok⟩),
    fun h x hx => (mem_filter.mp hx).elim (h x)⟩

section Erase
variable [BEq α] [LawfulBEq α]

theorem finite_perm_cons_erase {a : α} {l : List α} (h : a ∈ l) :
    l.Perm (a :: l.erase a) := by
  induction l with
  | nil => cases h
  | cons b bs ih =>
    by_cases e : (b == a) = true
    · cases eq_of_beq e
      rw [erase_cons_head]
    · rw [erase_cons_tail e]
      have m := (mem_cons.mp h).resolve_left (fun eq => e (beq_iff_eq.mpr eq.symm))
      exact ((ih m).cons b).trans (.swap a b _)

theorem finite_length_erase_of_mem {a : α} {l : List α} (h : a ∈ l) :
    (l.erase a).length = l.length - 1 := by
  rw [show l.length = (a :: l.erase a).length from (finite_perm_cons_erase h).length_eq]
  rfl

theorem finite_mem_erase_of_ne {a b : α} {l : List α} (ne : a ≠ b) :
    a ∈ l.erase b ↔ a ∈ l := by
  refine ⟨mem_of_mem_erase, fun h => ?_⟩
  induction l with
  | nil => cases h
  | cons x xs ih =>
    by_cases e : (x == b) = true
    · cases eq_of_beq e
      rw [erase_cons_head]
      exact (mem_cons.mp h).resolve_left ne
    · rw [erase_cons_tail e, mem_cons]
      exact (mem_cons.mp h).imp_right ih

theorem Nodup.finite_not_mem_erase {l : List α} {a : α} (nd : l.Nodup) :
    a ∉ l.erase a := by
  induction l with
  | nil => intro h; cases h
  | cons x xs ih =>
    by_cases e : (x == a) = true
    · cases eq_of_beq e
      rw [erase_cons_head]
      exact (nodup_cons.mp nd).1
    · rw [erase_cons_tail e]
      intro h
      exact (mem_cons.mp h).elim (fun eq => e (beq_iff_eq.mpr eq.symm))
        (ih (nodup_cons.mp nd).2)

theorem Nodup.finite_mem_erase_iff {l : List α} {b a : α} (nd : l.Nodup) :
    a ∈ l.erase b ↔ a ≠ b ∧ a ∈ l := by
  constructor
  · intro h
    exact ⟨fun eq => nd.finite_not_mem_erase (eq ▸ h), mem_of_mem_erase h⟩
  · rintro ⟨ne, h⟩
    exact (finite_mem_erase_of_ne ne).mpr h
end Erase

section Permutation
variable [DecidableEq α]

theorem finite_perm_iff_count {l₁ l₂ : List α} :
    l₁.Perm l₂ ↔ ∀ a, count a l₁ = count a l₂ := by
  refine ⟨Perm.count_eq, fun counts => ?_⟩
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact .nil
    | cons x xs =>
      have h := counts x
      rw [count_cons_self, count_nil] at h
      exact (Nat.succ_ne_zero _ h.symm).elim
  | cons x xs ih =>
    have hx : x ∈ l₂ := count_pos_iff.mp (by
      rw [← counts, count_cons_self]
      exact Nat.succ_pos _)
    have p := finite_perm_cons_erase hx
    have q : xs.Perm (l₂.erase x) := by
      apply ih
      intro y
      have h := (counts y).trans (p.count_eq y)
      rw [count_cons, count_cons] at h
      exact Nat.add_right_cancel h
    exact (q.cons x).trans p.symm

theorem finite_isPerm_iff {l₁ l₂ : List α} :
    l₁.isPerm l₂ = true ↔ l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    rw [isPerm, isEmpty_iff]
    exact ⟨fun h => h ▸ Perm.nil, fun h => h.symm.eq_nil⟩
  | cons x xs ih =>
    rw [isPerm, Bool.and_eq_true, contains_iff_mem, ih]
    constructor
    · rintro ⟨hx, p⟩
      exact (p.cons x).trans (finite_perm_cons_erase hx).symm
    · intro p
      have hx : x ∈ l₂ := p.mem_iff.mp mem_cons_self
      exact ⟨hx, (p.trans (finite_perm_cons_erase hx)).cons_inv⟩
end Permutation

theorem finite_pairwise_lt_range {n : Nat} : Pairwise (· < ·) (range n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [range_succ, pairwise_append]
    refine ⟨ih, pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    cases mem_singleton.mp hy
    exact mem_range.mp hx

theorem finite_nodup_range {n : Nat} : (range n).Nodup :=
  finite_pairwise_lt_range.imp (fun h => Nat.ne_of_lt h)

end List
