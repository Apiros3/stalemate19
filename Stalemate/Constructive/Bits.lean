import Init

/-! Constructive arithmetic facts for masks and machine words. -/
namespace Nat

theorem finite_add_right_eq_self {a b : Nat} : a + b = a ↔ b = 0 :=
  ⟨fun h => Nat.add_left_cancel (k := 0) h, fun h => h ▸ rfl⟩

theorem finite_self_eq_add_right {a b : Nat} : a = a + b ↔ b = 0 :=
  Iff.trans eq_comm finite_add_right_eq_self

/-- The two addends have opposite low bits. Dividing both by two
    preserves the same invariant at the next position. -/
theorem finite_complement {n x y : Nat} (sum : x + y + 1 = 2^n) (i : Nat) :
    y.testBit i = (decide (i < n) && !x.testBit i) := by
  induction n generalizing x y i with
  | zero =>
    have hy : y = 0 := by rw [Nat.pow_zero] at sum; omega
    rw [hy]
    simp
  | succ n ih =>
    rw [Nat.pow_succ] at sum
    cases i with
    | zero =>
      rw [testBit_zero, testBit_zero, decide_eq_true (Nat.succ_pos n), Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      rw [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      constructor <;> intro h <;> omega
    | succ i =>
      rw [testBit_succ, testBit_succ, ih (x := x / 2) (y := y / 2) (by omega)]
      simp only [Nat.succ_lt_succ_iff]

theorem finite_testBit_two_pow_sub_one (n i : Nat) :
    (2^n - 1).testBit i = decide (i < n) := by
  have e : 0 + (2^n - 1) + 1 = 2^n := by
    rw [Nat.zero_add, Nat.sub_add_cancel (Nat.two_pow_pos n)]
  rw [finite_complement e]
  simp

theorem finite_and_two_pow_sub_one_eq_mod (x n : Nat) : x &&& 2^n - 1 = x % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_and, finite_testBit_two_pow_sub_one, testBit_mod_two_pow, Bool.and_comm]

end Nat

namespace BitVec

theorem finite_getLsbD_not {v i : Nat} {x : BitVec v} :
    (~~~x).getLsbD i = (decide (i < v) && !x.getLsbD i) := by
  change (~~~x).toNat.testBit i = (decide (i < v) && !x.toNat.testBit i)
  rw [not_def, toNat_xor, toNat_allOnes, Nat.testBit_xor, Nat.finite_testBit_two_pow_sub_one]
  by_cases h : i < v
  · rw [decide_eq_true h]
    cases x.toNat.testBit i <;> rfl
  · have high := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt h)
    rw [decide_eq_false h, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt high)]
    rfl

theorem finite_getElem_not {w : Nat} {x : BitVec w} {i : Nat} (h : i < w) :
    (~~~x)[i] = !x[i] := by
  rw [← getLsbD_eq_getElem h, ← getLsbD_eq_getElem (x := x) h, finite_getLsbD_not,
    decide_eq_true h, Bool.true_and]

theorem finite_neg_eq_not_add {w : Nat} (x : BitVec w) : -x = ~~~x + 1#w := by
  have sum : x.toNat + (2^w - 1 - x.toNat) + 1 = 2^w := by have := x.isLt; omega
  have rev : (~~~x).toNat = 2^w - 1 - x.toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    exact (finite_getLsbD_not (x := x) (i := i)).trans (Nat.finite_complement sum i).symm
  cases w with
  | zero => exact Subsingleton.elim _ _
  | succ w =>
    rw [toNat_eq, toNat_neg, toNat_add, rev, toNat_one (Nat.succ_pos _)]
    have e : 2^(w+1) - x.toNat = 2^(w+1) - 1 - x.toNat + 1 := by omega
    rw [e]

theorem finite_not_sub_one_eq_not_add_one {w : Nat} {x : BitVec w} :
    ~~~(x - 1#w) = ~~~x + 1#w := by
  have e := neg_sub (x := x) (y := 1#w)
  rw [finite_neg_eq_not_add, finite_neg_eq_not_add] at e
  exact (add_sub_cancel _ (1#w)).symm.trans ((congrArg (· - 1#w) e).trans (add_sub_cancel ..))

end BitVec

namespace UInt64

theorem finite_and_neg_one {a : UInt64} : a &&& -1 = a := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and]
  change a.toNat &&& 2^64 - 1 = a.toNat
  rw [Nat.finite_and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt a.toNat_lt]

theorem finite_neg_one_and {a : UInt64} : -1 &&& a = a :=
  by rw [UInt64.and_comm, finite_and_neg_one]

end UInt64
