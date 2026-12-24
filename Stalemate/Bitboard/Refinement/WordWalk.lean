import Stalemate.Constructive.Bits
import Stalemate.Bitboard.Cache.FastDiscard
import Stalemate.Bitboard.Engine.BitBasics
/-! A proof of the bit scan. Only 64 constant inputs are needed to check the
    population-count formula as used for the index of the lowest bit. -/
namespace BitSearch.Fast

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem bit_nat (x : U) (i : Nat) : bit x i = x.toNat.testBit i := rfl

theorem sq_nat (i : Nat) (hi : i<64) : (sq i).toNat = 2^i := by
  rw [sq,UInt64.toNat_shiftLeft]
  have es : i.toUInt64.toNat = i := Nat.mod_eq_of_lt (by change i < 18446744073709551616; omega)
  rw [es,Nat.mod_eq_of_lt hi,Nat.shiftLeft_eq,show (1 : U).toNat=1 from rfl,Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide) hi)

theorem bit_sq {i : Nat} (hi : i<64) (j : Nat) :
    bit (sq i) j = decide (i=j) := by
  rw [bit_nat,sq_nat i hi,Nat.testBit_two_pow]

theorem word_ext {x y : U} (h : ∀ i, i<64 → bit x i = bit y i) : x=y := by
  rw [←UInt64.toNat_inj]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<64
  · exact h i hi
  · have le := Nat.pow_le_pow_right (n:=2) (by decide) (show 64 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt le),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.toNat_lt le)]

private theorem low (x : U) (i : Nat) (pre : ∀ j, j<i → bit x j = false) (on : bit x i=true)
    (j : Nat) :
    bit (x-1) j = if j≤i then decide (j<i) else bit x j := by
  have h : x.toNat % 2^(i+1) = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow,←bit_nat]
    by_cases e : t=i
    · simp [e,on]
    by_cases l : t<i
    · simp [pre t l,Ne.symm e]
    · simp [show ¬t<i+1 by omega,Ne.symm e]
  obtain ⟨a,ha⟩ : ∃ a, x.toNat = 2^(i+1)*a+2^i :=
    ⟨x.toNat/2^(i+1), by rw [Nat.add_comm,← h,Nat.mod_add_div]⟩
  have bound : 2^i < 2^(i+1) := Nat.pow_lt_pow_of_lt (by decide) (by omega)
  have pos := Nat.two_pow_pos i
  have ge : (1:U) ≤ x := by rw [UInt64.le_iff_toNat_le]; change 1 ≤ x.toNat; omega
  rw [bit_nat,bit_nat,UInt64.toNat_sub_of_le _ _ ge,show (1:U).toNat=1 from rfl,
      ha,Nat.add_sub_assoc pos,Nat.testBit_two_pow_mul_add a (show 2^i-1 < 2^(i+1) by omega),
      Nat.testBit_two_pow_mul_add a bound, Nat.finite_testBit_two_pow_sub_one]
  simp [Nat.lt_succ_iff]; split <;> simp_all

private theorem pop_all : ∀ i ∈ List.range 64, pop (sq i - 1) = i := by decide +kernel

theorem low_step (x : U) (i : Nat) (hi : i<64)
    (pre : ∀ j, j<i → bit x j = false) (on : bit x i=true) :
    x≠0 ∧ lsb x=i ∧ (∀ j, j<i+1 → bit (eraseLow x) j=false) ∧
    ∀ j, i<j → bit (eraseLow x) j=bit x j := by
  have neg : 0-x = ~~~(x-1) := by
    rw [←UInt64.toBitVec_inj,UInt64.toBitVec_sub,UInt64.toBitVec_not,UInt64.toBitVec_sub]
    change (0#64-x.toBitVec) = ~~~(x.toBitVec-1#64)
    rw [BitVec.zero_sub,BitVec.finite_not_sub_one_eq_not_add_one,BitVec.finite_neg_eq_not_add]
  have same : x &&& (0-x) = sq i := by
    rw [neg]
    apply word_ext
    intro j hj
    rw [bit_sq hi]
    rw [bit,UInt64.toBitVec_and,BitVec.getLsbD_and,UInt64.toBitVec_not,BitVec.finite_getLsbD_not]
    change (bit x j && (decide (j<64) && !bit (x-1) j)) = _ 
    rw [low x i pre on j]
    by_cases e : j=i
    · simp [e,on,hi]
    by_cases l : j<i
    · simp [pre j l,Ne.symm e]
    · simp [show ¬j≤i by omega,Ne.symm e,hj]
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    simp [bit_nat] at on
  · rw [lsb,same]
    exact pop_all _ (List.mem_range.mpr hi)
  · intro j hj
    rw [eraseLow,bit,UInt64.toBitVec_and,BitVec.getLsbD_and]
    change (bit x j && bit (x-1) j)=_
    rw [low x i pre on j]
    by_cases h : j<i
    · simp [pre j h]
    · simp [show j=i by omega]
  · intro j hj
    rw [eraseLow,bit,UInt64.toBitVec_and,BitVec.getLsbD_and]
    change (bit x j && bit (x-1) j)=_
    simp [low x i pre on j,show ¬j≤i by omega]

#print axioms low_step
private theorem walk_aux {α : Type} (f : Nat → α → α) (x : U) (z : α)
    (n i fuel : Nat) (eq : i+n=64) (le : n≤fuel)
    (pre : ∀ j, j<i → bit x j = false) :
    walk f fuel x z = ((List.range' i n).filter (bit x)).foldl (fun a j => f j a) z := by
  induction n generalizing x z i fuel with
  | zero =>
    have hx : x=0 := by
      apply word_ext
      intro j hj
      rw [pre j (by omega)]
      simp [bit_nat]
    subst x
    cases fuel <;> simp [walk_zero,walk_succ]
  | succ n ih =>
    rw [List.range'_succ,List.filter_cons]
    by_cases on : bit x i = true
    · obtain ⟨nz,idx,low',hi⟩ := low_step x i (by omega) pre on
      cases fuel with
      | zero => exact False.elim (Nat.not_succ_le_zero n le)
      | succ fuel =>
        rw [walk_succ,if_neg (by simpa using nz),idx,if_pos on,List.foldl_cons,
          ih (eraseLow x) (f i z) (i+1) fuel (by omega) (by omega) low']
        congr 1
        apply List.filter_congr
        intro j hj
        obtain ⟨t,_,rfl⟩ := List.mem_range'.mp hj
        exact hi _ (by omega)
    · rw [if_neg on]
      apply ih x z (i+1) fuel (by omega) (by omega)
      intro j hj
      by_cases e : j=i
      · simpa [e] using on
      · exact pre j (by omega)

theorem walk_list {α : Type} (f : Nat → α → α) (x : U) (z : α) :
    walk f 64 x z = ((List.range 64).filter (bit x)).foldl (fun a j => f j a) z := by
  rw [List.range_eq_range']
  exact walk_aux f x z 64 0 64 rfl (Nat.le_refl _) (by intros; omega)
#print axioms walk_list

theorem bit_and (x y : U) (i : Nat) : bit (x &&& y) i = (bit x i && bit y i) := by
  simp only [bit,UInt64.toBitVec_and,BitVec.getLsbD_and]
theorem bit_or (x y : U) (i : Nat) : bit (x ||| y) i = (bit x i || bit y i) := by
  simp only [bit,UInt64.toBitVec_or,BitVec.getLsbD_or]
theorem bit_xor (x y : U) (i : Nat) : bit (x ^^^ y) i = (bit x i ^^ bit y i) := by
  simp only [bit,UInt64.toBitVec_xor,BitVec.getLsbD_xor]
theorem bit_not (x : U) {i : Nat} (hi : i<64) : bit (~~~x) i = !bit x i := by
  simp [bit,BitVec.finite_getLsbD_not,-BitVec.getElem_not,BitVec.finite_getElem_not,hi]
theorem bit_z (i : Nat) : bit 0 i = false := by simp [bit_nat]
theorem has_bit {x : U} {i : Nat} (hi : i<64) : x &&& sq i ≠ 0 ↔ bit x i=true := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro off
    apply h
    apply word_ext
    intro j _
    by_cases hj : i=j
    · subst j; simp [bit_and,bit_sq hi,bit_z];simpa using off
    · simp [bit_and,bit_sq hi,hj,bit_z]
  · intro h hz
    have := congrArg (fun w => bit w i) hz
    simp [bit_and,bit_sq hi,h,bit_z] at this

end BitSearch.Fast
