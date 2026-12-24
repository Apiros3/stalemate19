import Stalemate.Chess.Window

/-! The public statement and its finite decision procedures.
    The search here is the specification, independent of the native certificates.
    Importing this module performs no exhaustive search. -/
namespace Chess

/-- Decide existence at a given length by the verified reference search. -/
def decidePossibleAt (n : Nat) : Decidable (possibleAt n) :=
  decidable_of_iff (seek n start = true) (start_iff n)

/-- Restrict the lower bound to the finite set of strictly shorter lengths. -/
theorem least_iff_range (n : Nat) :
    LeastStalemate n ↔ possibleAt n ∧ ∀ k ∈ List.range n, ¬possibleAt k := by
  constructor
  · rintro ⟨found, lower⟩
    exact ⟨found, fun k hk h => (Nat.not_le_of_gt (List.mem_range.mp hk)) (lower k h)⟩
  · rintro ⟨found, shorter⟩
    exact ⟨found, fun k h => Nat.le_of_not_gt (fun lt => shorter k (List.mem_range.mpr lt) h)⟩

/-- A constructive decision for the minimum at any fixed length.
    Use named decisions to avoid changing instance search in downstream proofs. -/
def decideLeastStalemate (n : Nat) : Decidable (LeastStalemate n) := by
  letI := decidePossibleAt
  exact decidable_of_iff' _ (least_iff_range n)

end Chess
