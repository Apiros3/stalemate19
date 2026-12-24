import Stalemate.Bitboard.Kinds.KindReach
namespace BitSearch.Correct.Physical.Ray
open Chess Chess.Cpp BitSearch.Fast Site.Table
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
def test (s : Sq) : Prop := ∀ t ∈ squares, index s ≠ index t → aligned (index s) (index t)=true →
      ∀ u ∈ squares, bit (rays (index s) (index t)).snd (index u)=Chess.between s t u
instance (s : Sq) : Decidable (test s) := by unfold test; infer_instance
end BitSearch.Correct.Physical.Ray
