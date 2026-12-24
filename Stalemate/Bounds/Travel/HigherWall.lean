import Stalemate.Bounds.Travel.WallBarrier
namespace Chess.Routes
open Kind Ledger

/-! Increase every rook destination price on rank four to one.
    Arrivals there always cost one and neither castle ends there. -/
def higherBarrier (xs : List Nat) (d : Bool) (k : Kind) (s : Sq) :=
  if k=rook ∧ s.2=3 then 1 else wallBarrier xs d k s

variable {xs : List Nat} {d : Bool} {s : Sq} {k : Kind}

theorem higher_dominates (xs : List Nat) (d : Bool) (k : Kind) (s : Sq) :
    wallBarrier xs d k s ≤ higherBarrier xs d k s := by
  unfold higherBarrier
  split
  · next h => simp [wallBarrier,h.2]; split <;> decide
  · exact Nat.le_refl _

theorem higher_lower (xs : List Nat) (d : Bool) (k : Kind) (s : Sq) (r : s.2=2 ∨ s.2=3) :
    1 ≤ higherBarrier xs d k s := by
  cases k <;> rcases r with h|h <;> simp [higherBarrier,wallBarrier,wallFree,h]
  all_goals repeat first | split | omega | simp_all

theorem higher_two (xs : List Nat) (d : Bool) {x : Nat} (k : Kind) (selected : x ∈ xs) :
    higherBarrier xs d k (x,2)=2 := by
  simp [higherBarrier,wallBarrier,selected]

theorem higher_price {p : Pos} {k : Kind} {m : Move} {l : Labels}
    (eligible : ∀ x ∈ xs, supported x)
    (held : Held (wallMask xs d) (after p k m)) (good : Valid 5 p.board l)
    (ok : allowed p k m=true) (turn : p.turn=black) :
    higherBarrier xs d (bornKind p k m) m.dst ≤ higherBarrier xs d k m.src + wallFee xs m.dst ∧
    (isCastle k m=true →
      higherBarrier xs d rook (transit black (short m)) ≤ higherBarrier xs d rook (corner black (short m))) := by
  obtain ⟨bound,castle⟩ := wall_price eligible held good ok turn
  constructor
  · have hi := higher_dominates xs d k m.src
    rw [higherBarrier]
    split
    · next h => simp [wallFee,h.2]
    · omega
  · intro cs
    simpa [higherBarrier,transit,corner,back,black] using castle cs

theorem higher_opening (xs : List Nat) (d : Bool) : openingCheck (higherBarrier xs d) = true := by
  simp [openingCheck,openingPairs,files,List.range_succ,higherBarrier,wallBarrier,wallFree]

#print axioms higher_price
#print axioms higher_lower
end Chess.Routes
