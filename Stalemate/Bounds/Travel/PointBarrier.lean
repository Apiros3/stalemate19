import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Travel.BlackOpening
namespace Chess.Routes
open Kind

def active (i j x : Nat) := x=i ∨ x=j
instance (i j x) : Decidable (active i j x) := by unfold active; infer_instance

def onThird (i j : Nat) (s : Sq) := s.2=2 ∧ active i j s.1
instance (i j s) : Decidable (onThird i j s) := by unfold onThird; infer_instance

def freeRegion (i j : Nat) (k : Kind) (s : Sq) : Prop :=
  match k with
  | pawn | king => 4 ≤ s.2
  | knight => 5 ≤ s.2
  | rook => ¬active i j s.1 ∧ s.2≠2
  | bishop => s.2=7 ∧ (s.1=2 ∨ s.1=5)
  | queen => False
instance (i j k s) : Decidable (freeRegion i j k s) := by
  unfold freeRegion; cases k <;> infer_instance

def barrier (i j : Nat) (k : Kind) (s : Sq) : Nat :=
  if onThird i j s then 2 else if freeRegion i j k s then 0 else 1

def tariff (i j : Nat) (s : Sq) : Nat :=
  if 2 ≤ s.2 ∨ active i j s.1 then 1 else 0


def supported (f : Nat) : Prop := f=1 ∨ f=2 ∨ f=4 ∨ f=6
instance (f : Nat) : Decidable (supported f) := by unfold supported; infer_instance

variable {i j : Nat} {s t : Sq} {k : Kind}

private theorem no_promotion (src : freeRegion i j k s)
    (step : shape k s t=true) : promotes black k t=false := by
  by_cases e : k=pawn
  · subst k
    simp only [freeRegion] at src
    simp only [shape,black,nextRank,home,front,Bool.false_eq_true,if_false,promotes,back,
      Bool.not_false,if_true,decide_eq_false_iff_not,ne_eq,true_and] at step ⊢
    split at step <;> simp at step <;> arith
  · simp [promotes,e]

private theorem avoids (hi : supported i) (hj : supported j)
    (src : freeRegion i j k s) (step : shape k s t=true) (ht : t ∈ squares) :
    ¬ onThird i j t := by
  intro hit
  have bound := (mem_squares t).mp ht
  simp only [onThird,active,supported] at hit hi hj
  cases k <;> simp [freeRegion,shape,nextRank,black,home,front,one,two,near,orth,diag,active] at src step
  all_goals try arith
  · split at step <;> arith
  · rcases step with ordinary|⟨_,a|b⟩ <;> simp_all <;> arith

private theorem stays (src : freeRegion i j k s) (step : shape k s t=true)
    (ht : t ∈ squares) (low : ¬(2 ≤ t.2 ∨ active i j t.1)) : freeRegion i j k t := by
  have bound := (mem_squares t).mp ht
  simp only [active] at low
  cases k <;> simp [freeRegion,shape,nextRank,black,home,front,one,two,near,orth,diag,active] at src step ⊢
  all_goals try arith
  · split at step <;> arith
  · rcases step with ordinary|⟨_,a|b⟩ <;> simp_all <;> arith

private theorem bound (i j : Nat) (s : Sq) (k : Kind) :
    barrier i j k s ≤ if 2 ≤ s.2 ∨ active i j s.1 then 2 else 1 := by
  unfold barrier onThird; split <;> split <;> (try split) <;> arith

private theorem bellman (hi : supported i) (hj : supported j) (step : shape k s t=true)
    (ht : t ∈ squares) : reward (barrier i j) k t ≤ barrier i j k s + tariff i j t := by
  by_cases src : freeRegion i j k s
  · have notHit := avoids hi hj src step ht
    unfold reward
    rw [if_neg (show ¬promotes black k t=true by simp [no_promotion src step])]
    by_cases low : 2 ≤ t.2 ∨ active i j t.1
    · simp [barrier,notHit,tariff,low]; split <;> arith
    · simp [barrier,notHit,stays src step ht low]
  · have pay : 1 ≤ barrier i j k s := by simp [barrier,src]; split <;> decide
    have cap (z : Kind) : barrier i j z t ≤ barrier i j k s + tariff i j t := by
      have b := bound i j t z
      unfold tariff
      by_cases e : 2 ≤ t.2 ∨ active i j t.1 <;> simp only [e,if_true,if_false] at b ⊢ <;> arith
    unfold reward
    split
    · exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨cap knight,cap bishop⟩,
          Nat.max_le.mpr ⟨cap queen,cap rook⟩⟩
    · exact cap k

theorem pair_check (hi : supported i) (hj : supported j) :
    check (barrier i j) (tariff i j)=true := by
  apply (Bool.and_eq_true ..).mpr
  constructor
  · apply List.all_eq_true.mpr
    intro sh _
    apply decide_eq_true
    suffices zero : barrier i j rook (transit black sh)=0 by arith
    cases sh <;> simp [-not_imp,Decidable.not_imp_iff_and_not,transit,black,back,barrier,onThird,freeRegion,active,supported] at * <;> arith
  · apply List.all_eq_true.mpr
    intro k _
    apply List.all_eq_true.mpr
    intro t ht
    apply (Bool.or_eq_true ..).mpr
    right; apply List.all_eq_true.mpr
    intro s _
    by_cases step : shape k s t=true
    · simpa [step] using bellman hi hj step ht
    · simp [step]

theorem first_pair : check (barrier 2 4) (tariff 2 4) = true :=
  pair_check (by decide) (by decide)

theorem pair_opening (i j : Nat) : openingCheck (barrier i j) = true := by
  simp [openingCheck,openingPairs,files,List.range_succ,barrier,onThird,freeRegion]

#print axioms pair_check
#print axioms pair_opening
end Chess.Routes
