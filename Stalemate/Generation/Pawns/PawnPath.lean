import Stalemate.Tactic.ConstructiveOmega
import Std

/-!
Normalized pawn trajectories for survivor enumeration and cost bounds. Rank index 1 is the home rank, and 7 is promotion.
We allow a diagonal move without checking for a victim, and ignore obstacles.
An offering counts a victim on a rank with index 2 through 5. An en passant
capture lands on rank index 5 and removes a victim on rank index 4.

The price function charges a lower bound for a diagonal by its landing square.
The validity of each price in a real game, and the extraction of a trajectory
from a game, are separate from these path and dynamic programming lemmas.
-/
namespace PawnPath

abbrev Price := Nat → Nat → Nat
def dx (f j : Nat) := (j - f) + (f - j)
def minMoves (f j r : Nat) :=
  r - 1 - (if r ≥ 3 ∧ dx f j ≤ r - 3 then 1 else 0)
def minOffers (f j r : Nat) := dx f j - (r - 5)
def offered (victimRank : Nat) := if 2 ≤ victimRank ∧ victimRank ≤ 5 then 1 else 0

/-- A trace indexed by final file, final rank, move count, capture count,
    offering count, and total price of the captures. -/
inductive Path (price : Price) (f : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | start (inside : f < 8) : Path price f f 1 0 0 0 0
  | push {x r n c o v} (prev : Path price f x r n c o v) (room : r < 7) :
      Path price f x (r+1) (n+1) c o v
  | double {x n c o v} (prev : Path price f x 1 n c o v) :
      Path price f x 3 (n+1) c o v
  | capture {x r n c o v j victim} (prev : Path price f x r n c o v)
      (room : r < 7) (inside : j < 8) (diagonal : x+1 = j ∨ j+1 = x)
      (removed : victim = r+1 ∨ (r = 4 ∧ victim = r)) :
      Path price f j (r+1) (n+1) (c+1) (o + offered victim) (v + price j (r+1))

variable {price : Price} {f j r n c o v : Nat}

/-- A double advance saves exactly one move and uses two ranks without a capture. -/
theorem invariants (p : Path price f j r n c o v) :
    j < 8 ∧ 1 ≤ r ∧ r ≤ 7 ∧ dx f j ≤ c ∧ c ≤ n ∧ c ≤ o + (r-5) ∧
    (n+1 = r ∨ (n+2 = r ∧ c+3 ≤ r)) := by
  induction p with
  | start h => simp [dx,h]
  | push _ _ ih => arith
  | double _ ih => arith
  | capture _ _ _ _ _ ih =>
    unfold offered
    unfold dx at ih ⊢
    split <;> arith

theorem lower_bounds (p : Path price f j r n c o v) :
    dx f j ≤ r-1 ∧ minMoves f j r ≤ n ∧ minOffers f j r ≤ o := by
  have inv := invariants p
  unfold minMoves minOffers
  split <;> arith

/-- Both nested loops in pawnset contain the endpoint, and the endpoint's
    minimum move charge fits the available budget. -/
theorem pawnset {spent budget : Nat} (p : Path price f j r n c o v)
    (survivor : r ≤ 6) (fits : spent + n ≤ budget) :
    1 ≤ r ∧ r ≤ min 6 (if spent ≥ budget then 1 else 2 + budget - spent) ∧
    f - (r-1) ≤ j ∧ j ≤ min 7 (f+r-1) ∧
    spent + minMoves f j r ≤ budget ∧ minOffers f j r ≤ o := by
  have inv := invariants p
  obtain ⟨displacement,moves,offers⟩ := lower_bounds p
  unfold dx at displacement
  split <;> arith

theorem promotion (p : Path price f j 7 n c o v) : 5 ≤ n := by
  have inv := invariants p
  arith

theorem no_two_promotions {f' j' n' c' o' v' : Nat}
    (p : Path price f j 7 n c o v) (q : Path price f' j' 7 n' c' o' v') :
    9 < n + n' := Nat.add_le_add (promotion p) (promotion q)

-- Rank 0 is unused. The sentinel 100, as in makecost, need not be
-- larger than every possible price to prove a lower bound.
def table (fee : Price) (startFile : Nat) : Nat → Nat → Nat
  | 0, _ => 100
  | 1, x => if startFile = x then 0 else 100
  | k+2, x =>
    let prev := table fee startFile (k+1)
    min (prev x) (min (if 0 < x then prev (x-1) + fee x (k+2) else 100)
        (if x < 7 then prev (x+1) + fee x (k+2) else 100))

/-- Replacing a double step by two single steps leaves the offering price unchanged. -/
theorem makecost (p : Path price f j r n c o v) : table price f r j ≤ v := by
  induction p with
  | start _ => simp [table]
  | @push x r n c o v p room ih =>
    have hr := (invariants p).2.1
    cases r with
    | zero => arith
    | succ k =>
      rw [table]
      exact Nat.le_trans (Nat.min_le_left _ _) ih
  | double _ ih =>
    rw [table]
    refine Nat.le_trans (Nat.min_le_left _ _) ?_
    dsimp only
    rw [table]
    exact Nat.le_trans (Nat.min_le_left _ _) ih
  | @capture x r n c o v j victim p room inside diag removed ih =>
    have inv := invariants p
    cases r with
    | zero => arith
    | succ k =>
      rw [table]
      refine Nat.le_trans (Nat.min_le_right _ _) ?_
      rcases diag with h|h
      · refine Nat.le_trans (Nat.min_le_left _ _) ?_
        rw [if_pos (show 0 < j by arith), show j-1=x by arith]
        exact Nat.add_le_add_right ih _
      · refine Nat.le_trans (Nat.min_le_right _ _) ?_
        rw [if_pos (show j < 7 by arith), h]
        exact Nat.add_le_add_right ih _


/-- In each run the two accumulated charges, drops and nearby, add up
    to the selected table entries. Every branch must pass the budget test
    for all partial sums before reaching the complete pawn assignment. -/
def prefixFits (costs : List Nat) (budget : Nat) : Prop :=
  ∀ xs ys, costs = xs ++ ys → xs.sum ≤ budget

private theorem all_prefixes {costs : List Nat} {budget : Nat}
    (h : costs.sum ≤ budget) : prefixFits costs budget := by
  intro xs ys e
  have append : (xs ++ ys).sum = xs.sum + ys.sum := by
    clear e
    induction xs with
    | nil => simp
    | cons _ _ ih => simp [ih, Nat.add_assoc]
  rw [e, append] at h
  arith

/-- The supplementary pass includes the castled rook's f3 and f4 discounts.
    It skips equal totals. In that case even if individual charges differ,
    the original pass cannot have rejected an earlier prefix on total price. -/
theorem supplement (original corrected : List Nat) (budget : Nat)
    (within : corrected.sum ≤ budget) :
    (original.sum = corrected.sum ∧ prefixFits original budget) ∨
    (original.sum ≠ corrected.sum ∧ prefixFits corrected budget) := by
  by_cases eq : original.sum = corrected.sum
  · exact .inl ⟨eq,all_prefixes (eq.symm ▸ within)⟩
  · exact .inr ⟨eq,all_prefixes within⟩

end PawnPath
