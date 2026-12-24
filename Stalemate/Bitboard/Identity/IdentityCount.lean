import Stalemate.Bitboard.Identity.IdentityPop
namespace BitSearch.Fast.Load.Wide
set_option maxHeartbeats 850000
set_option maxRecDepth 50000

def count (n x : Nat) := ((List.range (8*n)).filter (x.testBit ·)).length
theorem more (n x : Nat) : count (n+1) x = octetBits (x%256)+count n (x/256) := by
  have lo : ((List.range 8).filter (x.testBit ·)).length=octetBits (x%256) := by
    unfold octetBits
    congr 1
    apply List.filter_congr
    intro i hi
    rw [show 256=2^8 by decide,Nat.testBit_mod_two_pow]
    simp [List.mem_range.mp hi]
  have hi : ((List.range (8*n)).filter ((x.testBit ·) ∘ fun i => 8+i)).length=count n (x/256) := by
    unfold count
    congr 1
    apply List.filter_congr
    intro i _
    simp only [Function.comp_def,show 256=2^8 by decide,Nat.testBit_div_two_pow,Nat.add_comm]
  rw [count,show 8*(n+1)=8+8*n by omega,List.range_add,List.filter_append,List.length_append,
    List.filter_map,List.length_map,lo,hi]

theorem mul (a b c d e f g h : Nat) (ha : a≤8) (hb : b≤8) (hc : c≤8)
    (hd : d≤8) (he : e≤8) (hf : f≤8) (hg : g≤8) (hh : h≤8) :
    (a+256*(b+256*(c+256*(d+256*(e+256*(f+256*(g+256*h)))))))*0x0101010101010101%2^64/2^56=
      a+(b+(c+(d+(e+(f+(g+h)))))) := by
  let high := b + 257*c + 0x010101*d + 0x01010101*e + 0x0101010101*f + 0x010101010101*g + 0x01010101010101*h
  let low := (a+b+c+d+e+f+g+h)*0x0101010101010101-high
  have decomp : (a+256*(b+256*(c+256*(d+256*(e+256*(f+256*(g+256*h)))))))*0x0101010101010101 =
      low + 2^64 * high := by unfold low high;omega
  rw [decomp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by unfold low high;omega)]
  unfold low high
  omega

theorem numeric (x : Nat) (hx : x<2^64) :
    H x * 0x0101010101010101 % 2^64 / 2^56 = count 8 x := by
  rw [step x (by omega),more 7 x]
  have h0 := (small (x%256) (by omega)).2.2.2.2
  rw [step (x/256) (by omega),more 6 (x/256)]
  have h1 := (small ((x/256)%256) (by omega)).2.2.2.2
  rw [step ((x/256)/256) (by omega),more 5 ((x/256)/256)]
  have h2 := (small (((x/256)/256)%256) (by omega)).2.2.2.2
  rw [step (((x/256)/256)/256) (by omega),more 4 (((x/256)/256)/256)]
  have h3 := (small ((((x/256)/256)/256)%256) (by omega)).2.2.2.2
  rw [step ((((x/256)/256)/256)/256) (by omega),more 3 ((((x/256)/256)/256)/256)]
  have h4 := (small (((((x/256)/256)/256)/256)%256) (by omega)).2.2.2.2
  rw [step (((((x/256)/256)/256)/256)/256) (by omega),more 2 (((((x/256)/256)/256)/256)/256)]
  have h5 := (small ((((((x/256)/256)/256)/256)/256)%256) (by omega)).2.2.2.2
  rw [step ((((((x/256)/256)/256)/256)/256)/256) (by omega),more 1 ((((((x/256)/256)/256)/256)/256)/256)]
  have h6 := (small (((((((x/256)/256)/256)/256)/256)/256)%256) (by omega)).2.2.2.2
  rw [step (((((((x/256)/256)/256)/256)/256)/256)/256) (by omega),more 0 (((((((x/256)/256)/256)/256)/256)/256)/256)]
  have h7 := (small ((((((((x/256)/256)/256)/256)/256)/256)/256)%256) (by omega)).2.2.2.2
  rw [show ((((((((x/256)/256)/256)/256)/256)/256)/256)/256)=0 by omega,show H 0=0 by decide,show count 0 0=0 by decide,Nat.mul_zero,Nat.add_zero]
  exact mul _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7

theorem pop_all (x : U) : pop x=((List.range 64).filter (bit x)).length := by
  have p : (countPairs x).toNat=P x.toNat := by
    have ok : x >>> 1 &&& 0x5555555555555555 ≤ x := by
      rw [UInt64.le_iff_toNat_le,UInt64.toNat_and,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
      exact Nat.le_trans Nat.and_le_left (Nat.div_le_self _ _)
    rw [countPairs,UInt64.toNat_sub_of_le _ _ ok,UInt64.toNat_and,UInt64.toNat_shiftRight,
       Nat.shiftRight_eq_div_pow];rfl
  have q : (countQuads (countPairs x)).toNat=Q (P x.toNat) := by
    rw [countQuads,UInt64.toNat_add,UInt64.toNat_and,UInt64.toNat_and,UInt64.toNat_shiftRight,
       Nat.shiftRight_eq_div_pow,p]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (bound _) (by decide : 2*M2<2^64))
  have o : (countOctets (countQuads (countPairs x))).toNat=H x.toNat := by
    rw [countOctets,UInt64.toNat_and,UInt64.toNat_add,UInt64.toNat_shiftRight,
       Nat.shiftRight_eq_div_pow,q]
    have a := bound (P x.toNat)
    unfold M2 at a
    have ok : Q (P x.toNat)+Q (P x.toNat)/16<2^64 := by omega
    exact congrArg (fun z => z &&& M4) (Nat.mod_eq_of_lt ok)
  change ((countOctets (countQuads (countPairs x)) * 0x0101010101010101) >>> 56).toNat=_
  rw [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,UInt64.toNat_mul,o]
  exact numeric _ x.toNat_lt

#print axioms pop_all
end BitSearch.Fast.Load.Wide
