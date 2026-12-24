import Stalemate.Bitboard.Model.BitSearch

/-! Every application of eraseLow clears at least one further low bit.
    A mask of n bits is empty after n iterations. -/
namespace BitSearch.Fast

def clear : Nat → U → U
  | 0,x => x
  | n+1,x => clear n (eraseLow x)

private theorem next_low (x : U) (k : Nat)
    (h : ∀ j, j<k → x.toNat.testBit j=false) :
    ∀ j, j<k+1 → (eraseLow x).toNat.testBit j=false := by
  intro j hj
  rw [eraseLow,UInt64.toNat_and,Nat.testBit_and]
  by_cases low : j<k
  · rw [h j low,Bool.false_and]
  have eq : j=k := by omega
  subst j
  have aligned : 2^k ∣ x.toNat := by
    rw [Nat.dvd_iff_mod_eq_zero]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases lt : j<k
    · simp [Nat.testBit_mod_two_pow,lt,h j lt]
    · simp [Nat.testBit_mod_two_pow,lt]
  by_cases zero : x.toNat=0
  · simp [zero]
  have ge : (1:UInt64) ≤ x := by rw [UInt64.le_iff_toNat_le]; change 1 ≤ x.toNat; omega
  rw [UInt64.toNat_sub_of_le _ _ ge, show (1:UInt64).toNat=1 from rfl]
  obtain ⟨a,ha⟩ := aligned
  cases a with
  | zero => simp [ha]
  | succ a =>
    have pos := Nat.two_pow_pos k
    have below : 2^k - 1 < 2^k := by omega
    rw [ha,Nat.mul_succ,Nat.add_sub_assoc pos,
      Nat.testBit_two_pow_mul_add a below,Nat.add_comm (2^k*a),Nat.testBit_two_pow_add_eq]
    simp [Nat.testBit_two_pow_mul]

private theorem clear_low (n k : Nat) (x : U)
    (h : ∀ j, j<k → x.toNat.testBit j=false) (bound : x.toNat < 2^(k+n)) :
    clear n x = 0 := by
  induction n generalizing k x with
  | zero =>
    rw [clear,←UInt64.toNat_inj]
    change x.toNat=0
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases lt : j<k
    · simp [h j lt]
    · have big : x.toNat < 2^j :=
        Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow big]
  | succ n ih =>
    rw [clear]
    apply ih (k+1) _ (next_low x k h)
    rw [eraseLow,UInt64.toNat_and, show k+1+n=k+(n+1) by omega]
    exact Nat.lt_of_le_of_lt Nat.and_le_left bound

theorem clear_bits {x : U} {n : Nat} (h : x.toNat < 2^n) : clear n x = 0 :=
  clear_low n 0 x (by intros; omega) (by simpa using h)

theorem clear16 {x : U} (h : x.toNat < 65536) : clear 16 x = 0 :=
  clear_bits h

#print axioms clear16
end BitSearch.Fast
