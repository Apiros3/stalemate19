import Stalemate.Bitboard.Cache.CacheTransfer
import Stalemate.Bitboard.Cache.FastDiscard
import Stalemate.Bitboard.Cache.FastBoardProof
import Stalemate.Bitboard.Cache.FastGroupProof
import Stalemate.Bitboard.Engine.StreamProof
import Stalemate.Bitboard.Engine.Reach
import Stalemate.Bitboard.Traversal.BitFileCheck
import Stalemate.Generation.Filters.PostPipeline

/-! Shared interface between the bitboard model and the reference proof. -/
namespace BitSearch.Fast
open BitSearch.Correct

/-- Update used in the non-castling White case of step. It requires the
source and destination identity layout, including the new kind after a
promotion. It does not assume equality of the parent and child demand. -/
theorem delta (r : Config) (b child : Board) (i t pr : Nat) (hi : i<16)
    (target : r.tar[i]! ≠ 64) (dst : child.pos i = t)
    (sameKind : pr=6 → child.kind i=b.kind i)
    (stable : ∀ j < 16, j ≠ i → b.pos j = child.pos j ∧ b.kind j = child.kind j) :
    need r child false = need r b false - r.cost b i (b.pos i) +
        (if pr==6 then r.cost b i t else r.cost child i t) := by
  have h := single_delta (r:=r) (p:=false) (b:=b) (t:=child) rfl rfl hi stable
  rw [h]
  simp [bill,target,fromSquare,joint,dst]
  by_cases p : pr=6
  · simp [p,Config.cost,sameKind p]
  · simp [p]

/-- Combined archive criterion. The bit check here uses the original
bitboard traversal. Application to Fast.go also requires the optimized
traversal correspondence. Both sets of local obligations are explicit. -/
theorem archive_minimum (odd : Chess.Verification.Batch 17) (even : Chess.Verification.Batch 18)
    (a b : Row → Config)
    (ga : Chess.Post.Configured odd) (gb : Chess.Post.Configured even)
    (ra : Representation odd a) (rb : Representation even b)
    (ca : bitCheck odd a = true) (cb : bitCheck even b = true) :
    Chess.LeastStalemate 19 :=
  Chess.Post.minimum_configured odd even ga gb
    ((bit_eq (.inl rfl) ra).symm.trans ca) ((bit_eq (.inr rfl) rb).symm.trans cb)

#print axioms delta
#print axioms archive_minimum
end BitSearch.Fast
