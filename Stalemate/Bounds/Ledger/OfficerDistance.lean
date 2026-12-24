import Stalemate.Bounds.Ledger.CastleLedger

/-! Concrete lower bounds for the empty-board officer walks. Only the
    knight rows b1/g1 enter the search. Their triangle inequalities are
    checked directly by kernel reduction. -/
namespace Chess.Ledger
open Kind

/-- Row starting on b1, indexed by 8*rank + file. -/
def bKnight (s : Sq) : Nat :=
  [3,0,3,2,3,2,3,4,
   2,3,2,1,2,3,4,3,
   1,2,1,4,3,2,3,4,
   2,3,2,3,2,3,4,3,
   3,2,3,2,3,4,3,4,
   4,3,4,3,4,3,4,5,
   3,4,3,4,3,4,5,4,
   4,5,4,5,4,5,4,5].getD (8*s.2+s.1) 0

def knightTravel (s t : Sq) : Nat :=
  if s=(1,0) then bKnight t else if s=(6,0) then bKnight (7-t.1,t.2) else 0

def knightCheck (t u : Sq) : Bool :=
  if (one t.1 u.1 && two t.2 u.2) || (two t.1 u.1 && one t.2 u.2) then
    decide (knightTravel (1,0) u ≤ knightTravel (1,0) t + 1 ∧
            knightTravel (6,0) u ≤ knightTravel (6,0) t + 1)
  else true

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem knight_checked : (squares.all fun t => squares.all (knightCheck t)) = true := by
  decide +kernel

theorem knight_triangle {s t u : Sq} (step : OfficerStep knight t u) :
    knightTravel s u ≤ knightTravel s t + 1 := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp knight_checked t step.1) u step.2.1
  have hop := (Bool.and_eq_true ..).mp step.2.2.2 |>.2
  simp only [knightCheck,hop,if_true,decide_eq_true_eq] at check
  by_cases a : s=(1,0)
  · rw [a]; exact check.1
  by_cases b : s=(6,0)
  · rw [b]; exact check.2
  simp [knightTravel,a,b]

def deltaCoord (a b : Nat) := max (a-b) (b-a)

def kingTravel (s t : Sq) : Nat :=
  max (deltaCoord s.1 t.1) (deltaCoord s.2 t.2)

def quickTravel (ray : Sq → Sq → Bool) (s t : Sq) : Nat :=
  if s=t then 0 else if ray s t then 1 else 2

def colour (s : Sq) : Nat := (s.1+s.2)%2

def officerDistance : Kind → Sq → Sq → Nat
  | pawn, _, _ => 0
  | knight, s, t => knightTravel s t
  | king, s, t => kingTravel s t
  | bishop, s, t => if colour s = colour t then quickTravel diag s t else 99
  | rook, s, t => quickTravel orth s t
  | queen, s, t => quickTravel (fun a b => orth a b || diag a b) s t

theorem quick_triangle {s t u : Sq} {ray : Sq → Sq → Bool} (step : ray t u=true) :
    quickTravel ray s u ≤ quickTravel ray s t + 1 := by
  by_cases tie : s=t
  · subst s
    simp [quickTravel,step]
    split <;> decide
  · unfold quickTravel
    simp only [if_neg tie]
    repeat first | split | decide

theorem delta_step {s t u : Nat} (h : near t u = true) :
    deltaCoord s u ≤ deltaCoord s t + 1 := by
  simp only [near,one,Bool.or_eq_true,decide_eq_true_eq] at h
  unfold deltaCoord
  omega

theorem king_triangle {s t u : Sq} (step : OfficerStep king t u) :
    kingTravel s u ≤ kingTravel s t + 1 := by
  have nearStep := step.2.2.2
  simp only [attacks,Bool.and_eq_true] at nearStep
  exact Nat.max_le.mpr ⟨Nat.le_trans (delta_step nearStep.2.1)
    (Nat.add_le_add_right (Nat.le_max_left _ _) _),Nat.le_trans (delta_step nearStep.2.2)
    (Nat.add_le_add_right (Nat.le_max_right _ _) _)⟩

theorem officerDistance_admissible : Admissible officerDistance := by
  constructor
  · intro z s _
    cases z with
    | knight =>
      by_cases a : s=(1,0)
      · subst s; decide
      by_cases b : s=(6,0)
      · subst s; decide
      simp [officerDistance,knightTravel,a,b]
    | _ => simp [officerDistance,quickTravel,kingTravel,deltaCoord]
  · intro z s _ t u step
    cases z with
    | pawn => exact (step.2.2.1 rfl).elim
    | king => exact king_triangle step
    | knight => exact knight_triangle step
    | rook => exact quick_triangle (ray:=orth) ((Bool.and_eq_true ..).mp
        ((Bool.and_eq_true ..).mp step.2.2.2).2).1
    | queen =>
      exact quick_triangle (ray:=fun a b => orth a b || diag a b)
        ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp step.2.2.2).2).1
    | bishop =>
      have ray : diag t u=true := ((Bool.and_eq_true ..).mp
        ((Bool.and_eq_true ..).mp step.2.2.2).2).1
      have same : colour t = colour u := by
        have q := of_decide_eq_true ray
        unfold colour; omega
      simp only [officerDistance,same]
      split
      · exact quick_triangle ray
      · decide

theorem Shared.travel_bound {mode : Option Bool} {p : Pos} {l : Labels}
    (share : Shared mode p l) {s : Sq} {z : Kind}
    (occ : p.board s=some (white,z)) (rank : (l s).origin.2=0) :
    refCost mode (l s).origin + officerDistance z (refSquare mode (l s).origin) s ≤ (l s).paid :=
  share.price officerDistance_admissible occ rank

#print axioms officerDistance_admissible
#print axioms Shared.travel_bound

end Chess.Ledger
