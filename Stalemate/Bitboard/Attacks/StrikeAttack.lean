import Stalemate.Bitboard.Attacks.StrikeProof
import Stalemate.Bitboard.Attacks.StrikeLocal
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast Flags
set_option maxHeartbeats 800000
set_option maxRecDepth 18000
variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim} {s : Sq}
  {p : Chess.Board} {b : BitSearch.Board} {cfg : Config}

theorem Palette.attackEq (pal : Palette b p) (hs : s∈squares) (d : Side) :
    b.attacked geometry (index s) (col d)=Chess.attacked p d s :=
  pal.fromClear hs d (fun _ ha => pal.clearEq ha hs)

theorem Aligned.checkEq (path : History cfg r x n) (h : Aligned r x n v) (geo : cfg.g=BitSearch.geometry) :
    x.b.check cfg.g x.c=Chess.inCheck n.p := by
  have pal := h.palette (path.masks geo)
  have color : x.c=col n.p.turn := h.color
  obtain ⟨pos,inside⟩ := h.kingAt n.p.turn
  rw [BitSearch.Board.check,color,pos,geo,pal.attackEq inside,Chess.inCheck]

#print axioms Palette.attackEq
#print axioms Aligned.checkEq
end BitSearch.Correct.Physical
