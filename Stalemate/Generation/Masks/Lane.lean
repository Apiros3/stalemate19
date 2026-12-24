import Stalemate.Bounds.Travel.BlackMoves
namespace Chess.Batch

def unpack (bits : Kind → Nat) : Routes.Potential := fun k s =>
  (((bits k >>> (16*(8*s.2+s.1))) % 65536)+1)/2

def stride : Nat := (2^1024-1)/65535

private theorem stride_ok {i : Nat} (hi : i<64) :
    (stride / 2^(16*i)) % 65536 = 1 ∧ stride % 2^(16*i) * 32768 < 2^(16*i) := by
  have val : ((List.range 64).all fun j => decide
    ((stride / 2^(16*j)) % 65536 = 1 ∧ stride % 2^(16*j) * 32768 < 2^(16*j))) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp val i (List.mem_range.mpr hi))

private theorem scaled {i c : Nat} (hi : i<64) (hc : c ≤ 32768) :
    (stride * c / 2^(16*i)) % 65536 = c := by
  let z := 2^(16*i)
  have pos : 0 < z := Nat.pow_pos (by decide)
  obtain ⟨one,small⟩ := stride_ok hi
  have fits : stride % z * c < z := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) small
  have eq : stride * c = stride%z*c + z * (stride / z * c) := by
    rw [←Nat.mul_assoc,←Nat.add_mul,Nat.mod_add_div]
  change stride * c / z % 65536 = c
  rw [eq,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt fits,Nat.zero_add,←Nat.mod_mul_mod]
  rw [show stride/z%65536 = 1 from one,Nat.one_mul,Nat.mod_eq_of_lt (by omega)]

/-- Each field stores twice the price. Round up on input so even a carry
    from a preceding field cannot make a false comparison succeed.
    No well-formedness assumption is needed for the submitted word. -/
theorem high {word i u : Nat} (hi : i<64) (size : u ≤ 16384)
    (bit : (word + stride * (32768 - 2*u)).testBit (15+16*i)=true) :
    u ≤ (((word >>> (16*i)) % 65536)+1)/2 := by
  have scale := scaled (i:=i) (c:=32768-2*u) hi (by omega)
  have pos : 0 < 2^(16*i) := Nat.pow_pos (by decide)
  rw [Nat.testBit_add,show 15=0+15 by rfl,Nat.testBit_add,Nat.testBit_zero] at bit
  rw [Nat.shiftRight_eq_div_pow]
  have e := of_decide_eq_true bit
  have carry (x y d : Nat) (p : 0 < d) :
      (x + y) / d = x / d + y / d + (x % d + y % d) / d := by
    have split : x + y = x % d + y % d + d * (x / d + y / d) := by
      rw [Nat.mul_add]
      have a := Nat.mod_add_div x d
      have b := Nat.mod_add_div y d
      omega
    rw [split, Nat.add_mul_div_left _ _ p, Nat.add_comm]
  rw [carry _ _ _ pos,show 2^15=32768 by decide] at e
  have bound (x y d : Nat) (p : 0 < d) : (x % d + y % d) / d < 2 := by
    apply (Nat.div_lt_iff_lt_mul p).mpr
    have a := Nat.mod_lt x p
    have b := Nat.mod_lt y p
    omega
  have binary (x : Nat) (small : x < 2) : x = 0 ∨ x = 1 := by omega
  rcases binary _ (bound word (stride * (32768 - 2*u)) _ pos) with h|h <;>
    rw [h] at e <;> omega

#print axioms high
end Chess.Batch
