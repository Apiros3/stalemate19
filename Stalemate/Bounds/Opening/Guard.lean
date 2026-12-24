import Stalemate.Chess.Geometry
namespace Chess
open Kind

/-- Before either original Black rook can come down its file, its own pawn
    screen must be removed. At most one Black queen is available. -/
structure Guard (p : Pos) : Prop where
  screens : ∀ x, x = 0 ∨ x = 7 → ∃ r, 4 ≤ r ∧ r ≤ 6 ∧ p.board (x,r) = some (black,pawn)
  rooks : ∀ a ∈ squares, p.board a = some (black,rook) → a=(0,7) ∨ a=(7,7)
  queenOnly : ∃ u, ∀ a ∈ squares, p.board a = some (black,queen) → a=u
  sliders : ∀ a ∈ squares, ∀ z, p.board a = some (black,z) →
    z=rook ∨ z=bishop ∨ z=queen → a.2=7 ∨ a.2=1 ∨ a.2=2
end Chess
