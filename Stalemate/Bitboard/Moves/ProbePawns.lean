import Stalemate.Bitboard.Moves.ProbeCandidate
import Stalemate.Bitboard.Attacks.StrikeProof
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim}
  {cfg : Config} {s t : Sq} {p : Pos} {k : Kind} {m : Chess.Move}

theorem pawn_candidate (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) {s t : Sq} (hs : s∈squares) (ht : t∈squares)
    (own : n.p.board s=some (n.p.turn,.pawn)) (land : canLand n.p t=true) (z : Kind) :
    (bit (candid x.b cfg.g x.c (x.b.ours x.c ||| x.b.ours (1-x.c))
      (x.b.ours (1-x.c) ||| x.b.epBit) (index s)) (index t) &&
     (cfg.g.between[index s*64+index t]! &&& (x.b.ours x.c ||| x.b.ours (1-x.c)) == 0)) =
      pawnOK n.p ⟨s,t,z⟩ := by
  have pal := h.palette (path.masks geo)
  exact pawn_formula path h geo hs ht own land z (pal.clearEq hs ht) (pal.occupied ht)
#print axioms pawn_candidate
end BitSearch.Correct.Physical
