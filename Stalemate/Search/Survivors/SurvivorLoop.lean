import Stalemate.Search.Survivors.MaskStep
import Stalemate.Search.Reference.SearchCriterion

/-! Outer loops for survivor enumeration. The eight low bits are
    the only possible home officers. A subtraction before masking may
    borrow, so use its nonnegative representative modulo 256. -/
namespace Chess.Cpp.Survivor
open Ledger Deaths

def encode : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => 2 * encode n (fun i => f (i+1)) + (f 0).toNat

theorem read_encode (n : Nat) (f : Nat → Bool) (i : Nat) :
    (encode n f).testBit i = (decide (i<n) && f i) := by
  induction n generalizing f i with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode]
    cases i with
    | zero =>
      cases e : f 0 <;> simp [Nat.testBit_zero,e] <;> omega
    | succ i =>
      rw [Nat.testBit_succ]
      have w : (f 0).toNat ≤ 1 := by cases f 0 <;> decide
      rw [show (2 * encode n (fun i => f (i+1)) + (f 0).toNat) / 2 =
          encode n (fun i => f (i+1)) by omega, ih]
      simp

def mask (f : Sq → Bool) := encode 8 (fun i => f (i,0))
def unpack (bits : Nat) (s : Sq) :=
  decide (s.2=0 ∧ s.1<8) && bits.testBit s.1

def optional (mode : Option Bool) (tg : Targets) (a : Sq) :=
  decide (a.2=0) && !lane mode a &&
    (tg a).any fun t => decide (t.square=refSquare mode a)

theorem byte (f : Sq → Bool) : mask f < 256 := by
  apply Nat.lt_pow_two_of_testBit (n:=8)
  intro i hi
  simp [mask,read_encode,Nat.not_lt.mpr hi]

theorem picked {mode : Option Bool} {tg : Targets} {out : Labels} :
    mask (actualExtra mode tg out) &&& mask (optional mode tg) =
      mask (actualExtra mode tg out) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,mask,read_encode]
  cases e : tg (i,0) <;> simp [optional,actualExtra,e]
  exact fun a b c _ => ⟨a,b,c⟩

theorem decode {mode : Option Bool} {tg : Targets} {out : Labels} {a : Sq}
    (ha : a ∈ origins) :
    unpack (mask (actualExtra mode tg out)) a = actualExtra mode tg out a := by
  have row : a.1<8 ∧ (a.2=0 ∨ a.2=1) := by
    have h : (origins.all fun s => decide (s.1<8 ∧ (s.2=0 ∨ s.2=1)))=true :=
      by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h a ha)
  rcases a with ⟨x,y⟩
  simp only at row
  rcases row with ⟨small,rfl|rfl⟩
  · simp [unpack,mask,read_encode,small]
  · simp [unpack,actualExtra]

def pop (e : Nat) := (origins.filter (unpack e)).length

theorem pop_actual (mode : Option Bool) (tg : Targets) (out : Labels) :
    pop (mask (actualExtra mode tg out)) =
      (origins.filter (actualExtra mode tg out)).length :=
  congrArg List.length (List.filter_congr (fun _ h => decode h))

theorem pop_pos {e : Nat} (nonzero : 0<e) (small : e<256) : 0 < pop e := by
  obtain ⟨i,hi⟩ := Nat.ne_zero_implies_bit_true (by omega : e≠0)
  have low : i<8 := by
    apply Decidable.byContradiction; intro h
    have bound : 2^8 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    have le := Nat.testBit_implies_ge hi
    omega
  apply List.length_pos_of_mem (a:=(i,0))
  apply List.mem_filter.mpr
  exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr low,rfl⟩),
    by simp [unpack,low,hi]⟩

/-- probe receives the extra mask and spare moves after paying for all
    returns. It performs the obstacle-specific path and predecessor tests. -/
def visit (probe : Nat → Nat → Bool) (home spare : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, e =>
    if 2 * pop e ≤ spare && probe e (spare - 2 * pop e) then true
    else if spare < 2 then false
    else
      let next := (e + 256 - home) &&& home
      if next = 0 then false else visit probe home spare fuel next

theorem visit_complete {home spare t e fuel : Nat} {probe : Nat → Nat → Bool}
    (byteHome : home < 256) (sub : t &&& home=t)
    (room : 2 * pop t ≤ spare) (ok : probe t (spare - 2 * pop t)=true)
    (start : e &&& home=e) (le : e≤t) (steps : t-e<fuel) :
    visit probe home spare fuel e=true := by
  induction fuel generalizing e with
  | zero => omega
  | succ fuel ih =>
    rw [visit]
    by_cases eq : e=t
    · subst e; simp [room,ok]
    have small : t<256 := by
      have ub : t &&& home ≤ home := Nat.and_le_right
      omega
    have pos := pop_pos (by omega : 0<t) small
    obtain ⟨lt,ub⟩ := step byteHome start sub (by omega)
    have nonzero : (e + 256 - home) &&& home ≠ 0 := by omega
    split
    · rfl
    · simp only [if_neg (show ¬spare < 2 by omega), if_neg nonzero]
      exact ih (by rw [Nat.and_assoc,Nat.and_self]) ub (by omega)

def run (home forced : Nat) (probe : Nat → Nat → Bool) (budget : Nat) :=
  if budget < 2 * forced then false
  else visit probe home (budget - 2 * forced) 256 0

/-- Increment from used=0 through w, returning w+1 on failure. -/
def first (test : Nat → Bool) : Nat → Nat → Nat
  | 0, used => used
  | fuel+1, used => if test used then used else first test fuel (used+1)

theorem first_le {test : Nat → Bool} {fuel used b : Nat} (pass : test b=true)
    (lo : used ≤ b) (hi : b < used+fuel) :
    first test fuel used ≤ b ∧ test (first test fuel used) = true := by
  induction fuel generalizing used with
  | zero => omega
  | succ n ih =>
    rw [first]
    split
    · exact ⟨lo,by assumption⟩
    · next fail =>
      have ne : used ≠ b := by rintro rfl; contradiction
      exact ih (by omega) (by omega)

theorem returned {mode : Option Bool} {tg : Targets} {out : Labels}
    {probe : Nat → Nat → Bool} {forced b w : Nat}
    (cost : 2 * ((origins.filter (actualExtra mode tg out)).length + forced) ≤ b)
    (ok : probe (mask (actualExtra mode tg out))
      (b - 2 * forced - 2 * (origins.filter (actualExtra mode tg out)).length)=true)
    (limit : b ≤ w) :
    let test := run (mask (optional mode tg)) forced probe
    first test (w+1) 0 ≤ b ∧ test (first test (w+1) 0)=true := by
  apply first_le (b:=b) _ (Nat.zero_le _) (by omega)
  unfold run
  rw [if_neg (show ¬b < 2 * forced by omega)]
  apply visit_complete (byte _) (picked (out:=out))
  · rw [pop_actual]; omega
  · rw [pop_actual]; exact ok
  · simp
  · omega
  · simpa using byte (actualExtra mode tg out)

#print axioms returned
end Chess.Cpp.Survivor
