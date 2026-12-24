import Stalemate.Constructive.Bits
import Stalemate.Generation.Setup.SetupSWAR
namespace BitSearch.Fast.Load.Wide
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

def M1 : Nat := 0x5555555555555555
def M2 : Nat := 0x3333333333333333
def M4 : Nat := 0x0f0f0f0f0f0f0f0f
def P (x : Nat) := x - (x/2 &&& M1)
def Q (x : Nat) := (x &&& M2)+(x/4 &&& M2)
def R (x : Nat) := (x+x/16) &&& M4
def H (x : Nat) := R (Q (P x))

theorem split (x m t : Nat) (lim : x<2^64) (lo : m%256=t) (hi : m/256%2^56=m%2^56) :
    (x &&& m)=(x%256 &&& t)+256*(x/256 &&& m) := by
  have left : (x &&& m)%256=(x%256 &&& m%256) := Nat.and_mod_two_pow (n:=8)
  have top : (x &&& m)/256=(x/256 &&& m/256) := Nat.and_div_two_pow (n:=8)
  have right : x/256 &&& m/256=x/256 &&& m := by
    rw [Nat.and_comm,truncMask _ _ 56 (by omega),hi,← Nat.and_comm m (x/256)]
    exact (truncMask m (x/256) 56 (by omega)).symm
  rw [lo] at left
  rw [←left,←right,←top,Nat.mod_add_div]

theorem bound (x : Nat) : Q x ≤ 2*M2 := by
  have a : x &&& M2≤M2 := Nat.and_le_right
  have b : x/4 &&& M2≤M2 := Nat.and_le_right
  unfold Q;omega

theorem low (x : Nat) (lim : x<2^64) :
    Q (P x)=quads (pairs (x%256))+256*Q (P (x/256)) := by
  have p : P x=pairs (x%256)+256*P (x/256) := by
    have a : (x/2%256 &&& 85)=(x%256/2 &&& 85) := by
      rw [truncMask _ _ 7 (by decide)];congr 1;omega
    have b : x/2/256=x/256/2 := by omega
    have v : x%256/2 &&& 85 ≤ x%256/2 := Nat.and_le_left
    have w : x/256/2 &&& M1 ≤ x/256/2 := Nat.and_le_left
    unfold P pairs
    rw [split _ M1 85 (by omega) rfl rfl,a,b]
    omega
  have q (z : Nat) (le : z<2^64) : Q z=quads (z%256)+256*Q (z/256) := by
    have a : (z/4%256 &&& 51)=(z%256/4 &&& 51) := by
      rw [truncMask _ _ 6 (by decide)];congr 1;omega
    have b : z/4/256=z/256/4 := by omega
    unfold Q quads
    rw [split _ M2 51 le rfl rfl,split (z/4) M2 51 (by omega) rfl rfl,a,b]
    omega
  have byte := (small (x%256) (by omega)).1
  rw [q _ (by unfold P;omega),show P x%256=pairs (x%256) by omega,
    show P x/256=P (x/256) by omega]

theorem step (x : Nat) (lim : x<2^64) :
    H x=octetBits (x%256)+256*H (x/256) := by
  have mask (z : Nat) : z &&& 15=z%16 := Nat.finite_and_two_pow_sub_one_eq_mod z 4
  obtain ⟨_,a,_,t,_⟩ := small (x%256) (by omega)
  have high := low (x/256) (by omega)
  have y := (small (x/256%256) (by omega)).2.2.1
  have m : Q (P (x/256))%16≤4 := by omega
  have q := low x lim
  have b := bound (P x)
  unfold M2 at b
  have l : Q (P x)+Q (P x)/16<2^64 := by omega
  unfold H R
  rw [split _ M4 15 l rfl rfl,← t,octets,mask,mask,
    show (Q (P x)+Q (P x)/16)/256=Q (P (x/256))+Q (P (x/256))/16 by omega]
  rw [Nat.mod_mul_right_mod _ 16 16]
  congr 1
  omega
#print axioms step
end BitSearch.Fast.Load.Wide
