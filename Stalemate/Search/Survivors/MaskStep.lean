import Stalemate.Tactic.ConstructiveOmega
import Std

namespace Chess.Cpp.Survivor

private theorem high {e home : Nat} (a : e &&& home = e) :
    (e/2) &&& (home/2) = e/2 := by
  rw [←Nat.and_div_two,a]

private theorem low {e home : Nat} (a : e &&& home = e) :
    e%2=1 → home%2=1 := by
  intro odd
  have bit : (e &&& home)%2=1 := by rw [a,odd]
  exact (Nat.and_mod_two_eq_one.mp bit).2

/-- Filling all the excluded low bits with ones leaves the selected
    bits unchanged. This is the value just before incrementing. -/
private theorem filled {n home e : Nat} (h : home < 2^n) (a : e &&& home = e) :
    ((e + 2^n - 1 - home) &&& home) = e := by
  induction n generalizing home e with
  | zero =>
    simp only [Nat.pow_zero] at h
    have eq : home=0 := by arith
    rw [eq,Nat.and_zero] at a ⊢
    exact a
  | succ n ih =>
    rw [Nat.pow_succ] at h ⊢
    have even := low a
    have earlier := ih (home:=home/2) (by arith) (high a)
    let x := e + 2^n * 2 - 1 - home
    have div : x/2 = e/2 + 2^n - 1 - home/2 := by unfold x; arith
    have upper : (x &&& home)/2 = e/2 := by rw [Nat.and_div_two,div,earlier]
    have lower := Nat.and_mod_two_eq_one (a:=x) (b:=home)
    change x &&& home = e
    have data : x = e + 2^n * 2 - 1 - home := rfl
    arith

/-- General width version of the unsigned submask successor. -/
private theorem next {n home e t : Nat} (h : home < 2^n)
    (a : e &&& home = e) (b : t &&& home = t) (c : e < t) :
    e < ((e + 2^n - home) &&& home) ∧ ((e + 2^n - home) &&& home) ≤ t := by
  induction n generalizing home e t with
  | zero =>
    simp only [Nat.pow_zero] at h
    have small : t ≤ home := b ▸ (Nat.and_le_right (n:=t) (m:=home))
    arith
  | succ n ih =>
    rw [Nat.pow_succ] at h ⊢
    let x := e + 2^n * 2 - home
    have data : x = e + 2^n * 2 - home := rfl
    have lower := Nat.and_mod_two_eq_one (a:=x) (b:=home)
    have oddE := low a
    have oddT := low b
    change e < (x &&& home) ∧ (x &&& home) ≤ t
    by_cases first : e%2=0 ∧ home%2=1
    · have prior := filled (n:=n) (home:=home/2) (by arith) (high a)
      have div : x/2 = e/2 + 2^n - 1 - home/2 := by arith
      have upper : (x &&& home)/2 = e/2 := by rw [Nat.and_div_two,div,prior]
      arith
    · have prior := ih (home:=home/2) (by arith) (high a) (high b) (by arith)
      have div : x/2 = e/2 + 2^n - home/2 := by arith
      have upper : (x &&& home)/2 = ((e/2 + 2^n - home/2) &&& (home/2)) := by
        rw [Nat.and_div_two,div]
      arith

theorem step {home e t : Nat} (h : home < 256) (a : e &&& home = e) (b : t &&& home = t)
    (c : e < t) : e < ((e + 256 - home) &&& home) ∧ ((e + 256 - home) &&& home) ≤ t :=
  next (n:=8) h a b c

#print axioms step
end Chess.Cpp.Survivor
