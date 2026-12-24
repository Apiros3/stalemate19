import Stalemate.Bitboard.Loader.ProbeCastleJoin
import Stalemate.Bitboard.Attacks.StrikeAttack

namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS BitSearch.Fast

theorem castleMoves_eq {cfg : Config} {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim}
    (path : History cfg r x n) (h : Aligned r x n v) (geo : cfg.g=BitSearch.geometry)
    (src dst : U) : Paired (Mirrors cfg.g x n)
      (castleMoves x.b cfg.g x.c src dst) (subsetMoves n src dst true) := by
  rw [geo]
  have pal := h.palette (path.masks geo)
  exact Fort.castle_pairs h ⟨fun ha ht => pal.clearEq ha ht,fun hs d => pal.attackEq hs d⟩ src dst

#print axioms castleMoves_eq
end BitSearch.Correct.Physical
