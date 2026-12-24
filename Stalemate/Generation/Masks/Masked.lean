import Stalemate.Bounds.Travel.FullPrice
import Stalemate.Generation.Masks.Shadows
namespace Chess.Batch
open Routes Kind Ledger Reconstruct

def slide (k : Kind) : Prop := k=rook ∨ k=bishop ∨ k=queen
instance (k : Kind) : Decidable (slide k) := by unfold slide; infer_instance

def trim (k : Kind) (t : Sq) : List Nat → Nat
  | [] => incoming k t
  | x::xs =>
    let kept := if slide k then clearColumn x t &&& trim k t xs else trim k t xs
    kept ^^^ (kept &&& (1 <<< marker (x,1)))

theorem source_survives {s t : Sq} {k : Kind} (hs : s ∈ squares) (ht : t ∈ squares)
    (step : shape k s t=true) (xs : List Nat)
    (clear : ∀ x ∈ xs, x<8 ∧ s ≠ (x,1) ∧ (slide k → between s t (x,1)≠true)) :
    (trim k t xs).testBit (marker s) = true := by
  induction xs with
  | nil => exact covered hs ht step
  | cons x xs ih =>
    have old := ih (fun a h => clear a (by simp [h]))
    obtain ⟨hx,off,free⟩ := clear x (by simp)
    have miss : marker s ≠ marker (x,1) := by
      obtain ⟨a,b⟩ := (mem_squares _).mp hs
      intro eq
      apply off
      unfold marker at eq; simp only at eq
      apply Prod.ext <;> simp only <;> omega
    have zero : (1 <<< marker (x,1) : Nat).testBit (marker s) = false := by
      rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
      simp [miss,Ne.symm miss]
    simp only [trim,Nat.testBit_xor,Nat.testBit_and,zero,Bool.and_false,Bool.xor_false]
    split
    · next hk => rw [Nat.testBit_and,old,not_in_shadow hx hs ht (free hk)]; rfl
    · exact old

def validColumn (xs : List Nat) (bits : Kind → Nat) (f : Sq → Nat) (k : Kind) (t : Sq) : Bool :=
  let gap := Routes.reward (unpack bits) k t - f t
  gap == 0 || wallMask xs false t || (decide (gap ≤ 16384) &&
    ((bits k + stride * (32768 - 2*gap)) &&& trim k t xs) == trim k t xs)

def validGrid (xs : List Nat) (bits : Kind → Nat) (f : Sq → Nat) : Bool :=
  Routes.rookFree (unpack bits) &&
    Routes.kinds.all fun k => squares.all fun t => validColumn xs bits f k t

theorem gridRate {xs : List Nat} {key : List Int} {bits : Kind → Nat} {f : Sq → Nat}
    (all : ∀ x ∈ xs, x<8) (home : wallKey xs false key=true)
    (grid : validGrid xs bits f=true) : Rate key (unpack bits) f := by
  intro p q k m ms l out g ok side tail final
  rw [←final] at home
  have back := heldTrace tail (valid_step g ok) (heldKey (final_valid tail (valid_step g ok)) home)
  have byPass := bypassed ok side g back
  have source := ok
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at source
  have hs := (mem_squares _).mpr source.1.1.1.1.1.1
  have ht := (mem_squares _).mpr source.1.1.1.1.1.2
  obtain ⟨rookOk,byK⟩ := (Bool.and_eq_true ..).mp grid
  refine ⟨Nat.le_trans (reward_of_move (unpack bits) ok side) ?_,fun _ => rook_price rookOk _⟩
  simp only [bypass,Bool.and_eq_true,Bool.not_eq_true'] at byPass
  have covered := source_survives hs ht (shape_of_move ok side) xs (by
    intro x hx
    have bound := all x hx
    have marked : wallMask xs false (x,1)=true := by simp [wallMask,hx]
    refine ⟨bound,?_,?_⟩
    · intro eq; rw [eq,marked] at byPass; simp at byPass
    · intro ray
      have clear := byPass.2
      unfold slide at ray; rw [if_pos ray] at clear
      have no := List.all_eq_true.mp clear (x,1) ((mem_squares _).mpr ⟨bound,by simp⟩)
      simpa [marked] using no)
  have mem : k ∈ kinds := by cases k <;> decide
  have col := List.all_eq_true.mp (List.all_eq_true.mp byK k mem) m.dst ht
  simp only [validColumn,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at col
  rcases col with (easy|blocked)|⟨range,verified⟩
  · omega
  · rw [byPass.1.2] at blocked; contradiction
  · have bit := congrArg (fun z : Nat => z.testBit (marker m.src)) verified
    simp only [Nat.testBit_and,covered,Bool.and_true] at bit
    have src := (mem_squares _).mp hs
    have enough := high (i:=8*m.src.2+m.src.1) (by omega) range bit
    change _ ≤ unpack bits k m.src at enough
    omega

#print axioms gridRate
end Chess.Batch
