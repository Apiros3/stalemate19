import Stalemate.Constructive.Bits
import Stalemate.Generation.Setup.SetupRow
/-! Exactness of the SWAR population count on all 16-bit target masks.
Each byte is checked by kernel reduction. Three algebraic steps combine
the two bytes and account for the 64-bit modular multiplication. -/
namespace BitSearch.Fast.Load
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def pairs (x : Nat) := x - (x/2 &&& 85)
def quads (x : Nat) := (x &&& 51)+(x/4 &&& 51)
def octets (x : Nat) := (x+x/16) &&& 15

def octetBits (x : Nat) := ((List.range 8).filter (x.testBit ·)).length

theorem small (x : Nat) (h : x<256) :
    pairs x ≤ 170 ∧
    quads (pairs x) ≤ 68 ∧ quads (pairs x)%16 ≤ 4 ∧
    octets (quads (pairs x)) = octetBits x ∧ octetBits x ≤ 8 := by
  have all : (List.range 256).all (fun y =>
    decide (pairs y ≤ 170 ∧ quads (pairs y) ≤ 68 ∧ quads (pairs y)%16 ≤ 4 ∧
      octets (quads (pairs y)) = octetBits y ∧ octetBits y ≤ 8))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all x (List.mem_range.mpr h))

theorem splitMask (x m t : Nat) (lim : x<65536) (lo : m%256=t) (hi : m/256%256=t) :
    (x &&& m)=(x%256 &&& t) + 256*(x/256 &&& t) := by
  have left : (x &&& m)%256=(x%256 &&& t) := by
    have h : (x &&& m)%256=(x%256 &&& m%256) := Nat.and_mod_two_pow (n:=8)
    rw [lo] at h; exact h
  have right : (x &&& m)/256=(x/256 &&& t) := by
    have h : (x &&& m)/256=(x/256 &&& m/256) := Nat.and_div_two_pow (n:=8)
    have l : x/256<256 := by omega
    have p : (x/256 &&& m/256)%256=(x/256%256 &&& (m/256)%256) := Nat.and_mod_two_pow (n:=8)
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left l),Nat.mod_eq_of_lt l,hi] at p
    exact h.trans p
  rw [←left,←right,Nat.mod_add_div]

theorem truncMask (x t n : Nat) (lt : t<2^n) : x &&& t = x%2^n &&& t := by
  have h := Nat.and_mod_two_pow (a:=x) (b:=t) (n:=n)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right lt),Nat.mod_eq_of_lt lt] at h
  exact h

theorem stepPairs (x : Nat) (lim : x<65536) :
    x - (x/2 &&& 0x5555555555555555) = pairs (x%256) + 256*pairs (x/256) := by
  have low : (x/2%256 &&& 85)=(x%256/2 &&& 85) := by
    rw [truncMask _ _ 7 (by decide)]
    congr 1
    omega
  have high : x/2/256=x/256/2 := by omega
  rw [splitMask _ _ 85 (by omega) rfl rfl,low,high]
  have v : (x%256/2 &&& 85) ≤ x%256/2 := Nat.and_le_left
  have w : (x/256/2 &&& 85) ≤ x/256/2 := Nat.and_le_left
  unfold pairs
  omega

theorem stepQuads (x : Nat) (lim : x<65536) :
    (x &&& 0x3333333333333333) + (x/4 &&& 0x3333333333333333) =
    quads (x%256) + 256*quads (x/256) := by
  have low : (x/4%256 &&& 51)=(x%256/4 &&& 51) := by
    rw [truncMask _ _ 6 (by decide)]
    congr 1
    omega
  have high : x/4/256=x/256/4 := by omega
  rw [splitMask _ _ 51 lim rfl rfl,splitMask (x/4) _ 51 (by omega) rfl rfl,low,high]
  unfold quads
  omega

theorem stepOctets (x y : Nat) (xl : x≤68) (yl : y≤68) (yr : y%16≤4) :
    ((x+256*y+(x+256*y)/16) &&& 0x0f0f0f0f0f0f0f0f) = octets x + 256*octets y := by
  have mask (z : Nat) : z &&& 15=z%16 := Nat.finite_and_two_pow_sub_one_eq_mod z 4
  rw [splitMask _ _ 15 (by omega) rfl rfl,mask,mask]
  simp only [octets,mask]
  have up : (x+256*y+(x+256*y)/16)/256=y+y/16 := by omega
  rw [up]
  have lo : (x+256*y+(x+256*y)/16)%256%16=(x+x/16)%16 := by
    rw [Nat.mod_mul_right_mod _ 16 16]
    rw [show (x+256*y+(x+256*y)/16)=(x+x/16)+16*(17*y) by omega,Nat.add_mul_mod_self_left]
  rw [lo]

theorem multiply (x y : Nat) (xl : x≤8) (yl : y≤8) :
    (x+256*y)*0x0101010101010101%2^64/2^56=x+y := by
  have formula : (x+256*y)*0x0101010101010101=
      ((x+y)*0x0101010101010101-y)+2^64*y := by omega
  rw [formula,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  omega

def countPairs (a : U) : U := a - ((a >>> 1) &&& (0x5555555555555555 : U))
def countQuads (a : U) : U := (a &&& (0x3333333333333333 : U)) +
    ((a >>> 2) &&& (0x3333333333333333 : U))
def countOctets (a : U) := (a + (a >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : U)

theorem pair_eq (x : U) (h : x.toNat<65536) :
    (countPairs x).toNat = pairs (x.toNat%256) + 256*pairs (x.toNat/256) := by
  have ok : x >>> 1 &&& 0x5555555555555555 ≤ x := by
    rw [UInt64.le_iff_toNat_le,UInt64.toNat_and,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
    apply Nat.le_trans Nat.and_le_left (Nat.div_le_self _ _)
  rw [countPairs,UInt64.toNat_sub_of_le _ _ ok,UInt64.toNat_and,UInt64.toNat_shiftRight,
     Nat.shiftRight_eq_div_pow]
  exact stepPairs _ h

theorem quad_eq (x : U) (h : x.toNat<65536) :
    (countQuads x).toNat = quads (x.toNat%256) + 256*quads (x.toNat/256) := by
  rw [countQuads,UInt64.toNat_add,UInt64.toNat_and,UInt64.toNat_and,UInt64.toNat_shiftRight,
     Nat.shiftRight_eq_div_pow]
  have ok : (x.toNat &&& 0x3333333333333333) + (x.toNat/4 &&& 0x3333333333333333)<2^64 := by
    have a : x.toNat &&& 0x3333333333333333 ≤ x.toNat := Nat.and_le_left
    have b : x.toNat/4 &&& 0x3333333333333333 ≤ x.toNat/4 := Nat.and_le_left
    omega
  exact (Nat.mod_eq_of_lt ok).trans (stepQuads _ h)

theorem octet_eq (x : U) (h : x.toNat<65536) (a b : Nat) (eq : x.toNat=a+256*b)
    (al : a≤68) (bl : b≤68) (br : b%16≤4) :
    (countOctets x).toNat=octets a + 256*octets b := by
  rw [countOctets,UInt64.toNat_and,UInt64.toNat_add,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
  change ((x.toNat+x.toNat/16)%2^64 &&& 0x0f0f0f0f0f0f0f0f)=_
  rw [Nat.mod_eq_of_lt (by omega),eq]
  exact stepOctets _ _ al bl br

theorem numeric (x : U) (h : x.toNat<65536) :
    pop x=octetBits (x.toNat%256)+octetBits (x.toNat/256) := by
  obtain ⟨a1,a2,_,a3,a4⟩ := small (x.toNat%256) (by omega)
  obtain ⟨b1,b2,br,b3,b4⟩ := small (x.toNat/256) (by omega)
  have pair := pair_eq x h
  have quad := quad_eq (countPairs x) (by omega)
  have lo : (countPairs x).toNat%256=pairs (x.toNat%256) := by omega
  have hi : (countPairs x).toNat/256=pairs (x.toNat/256) := by omega
  rw [lo,hi] at quad
  have oct := octet_eq (countQuads (countPairs x)) (by omega) _ _ quad a2 b2 br
  rw [a3,b3] at oct
  change ((countOctets (countQuads (countPairs x)) * 0x0101010101010101) >>> 56).toNat=_
  rw [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,UInt64.toNat_mul,oct]
  exact multiply _ _ a4 b4

theorem pop_exact (x : U) (h : x.toNat<65536) :
    pop x=((List.range 16).filter (bit x)).length := by
  have lo : ((List.range 8).filter (bit x)).length=octetBits (x.toNat%256) := by
    unfold octetBits
    congr 1
    apply List.filter_congr
    intro i hi
    rw [show 256=2^8 by decide,Nat.testBit_mod_two_pow]
    simp [List.mem_range.mp hi,bit_nat]
  have hi : ((List.range 8).filter ((bit x) ∘ fun i => 8+i)).length=octetBits (x.toNat/256) := by
    unfold octetBits
    congr 1
    apply List.filter_congr
    intro i _
    simp only [Function.comp_def,show 256=2^8 by decide,Nat.testBit_div_two_pow,bit_nat,Nat.add_comm]
  rw [numeric x h,show 16=8+8 by decide,List.range_add,List.filter_append,List.length_append,
    List.filter_map,List.length_map,lo,hi]

#print axioms pop_exact
end BitSearch.Fast.Load
