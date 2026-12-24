import Stalemate.Bitboard.Simulation.ProbeCodes
import Stalemate.Bitboard.Moves.ProbePawns
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger Chess.Groups BitSearch.Fast
set_option maxHeartbeats 1400000
set_option maxRecDepth 40000

variable {cfg : Config} {x : Frame} {n : Node} {r : Chess.Cpp.Config}
  {v : Victim} {s t : Sq} {z k : Kind} {src dst : U}

theorem landing (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) (ht : t∈squares) :
    bit (~~~(x.b.ours x.c ||| x.b.ki)) (index t) = canLand n.p t := by
  have pal := h.palette (path.masks geo)
  have king : bit x.b.ki (index t)=_ := pal.piece .king t ht
  have color : x.c=Flags.col n.p.turn := h.color
  rw [bit_not _ (square_index_bound ht),bit_or,color,pal.color _ t ht,king,canLand]
  cases n.p.board t with
  | none => rfl
  | some z =>
    obtain ⟨d,k⟩ := z
    cases d <;> cases n.p.turn <;> cases k <;> rfl

theorem both_masks (h : Aligned r x n v) : occupancy x.b x.c=x.b.w ||| x.b.b := by
  rw [h.color]
  cases n.p.turn
  · exact UInt64.or_comm _ _
  · rfl

theorem enters (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) (hs : s∈squares) (ht : t∈squares)
    (own : n.p.board s=some (n.p.turn,k)) (land : canLand n.p t=true) :
    (bit (candid x.b cfg.g x.c (occupancy x.b x.c) (x.b.ours (1-x.c) ||| x.b.epBit)
      (index s)) (index t) && unobstructed x.b cfg.g x.c (index s) (index t)) =
      motion n.p k s t := by
  by_cases pawn : k=.pawn
  · subst k
    exact pawn_candidate path h geo hs ht own land .queen
  · have f : pieceIndex k≠5 := by cases k <;> simp_all [pieceIndex]
    rw [candid,(h.atPiece hs own).2.2.1,if_neg (mt beq_iff_eq.mp f),motion,if_neg pawn,
      unobstructed,both_masks h,geo]
    exact (h.palette (path.masks geo)).manEq hs ht n.p.turn k pawn

theorem shot_eq (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) (hs : s∈squares) (ht : t∈squares)
    (own : owns n.p n.p.turn s=true) (active : bit src (index s)=true) (dst : U) :
    (bit (shots x.b cfg.g x.c dst (index s)) (index t) &&
     unobstructed x.b cfg.g x.c (index s) (index t)) = logicalShot n src dst s t := by
  rw [shots,bit_and,bit_and,landing path h geo ht,logicalShot,active,Bool.true_and]
  cases land : canLand n.p t with
  | false => simp
  | true =>
    rw [←enters path h geo hs ht (own_has_kind own) land]
    cases bit dst (index t) <;> simp

theorem target_pair (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) (hs : s∈squares) (ht : t∈squares)
    (own : owns n.p n.p.turn s=true) (active : bit src (index s)=true) (dst : U) :
    Correct.Paired (Mirrors cfg.g x n)
      (atTarget x.b cfg.g x.c dst (index s) (index t)) (rowTarget n src dst s t) := by
  rw [atTarget,rowTarget_eq hs ht own]
  have eq := shot_eq path h geo hs ht own active dst
  by_cases good : logicalShot n src dst s t=true
  · have aim := eq.trans good
    rw [if_pos aim,if_pos good]
    have ⟨bit,openLine⟩ := Bool.and_eq_true_iff.mp aim
    have ⟨can,go⟩ := Bool.and_eq_true_iff.mp good
    exact mirror_lists path h geo hs ht (own_has_kind own) (Bool.and_eq_true_iff.mp can).2 go bit openLine
  · rw [eq,if_neg good,if_neg good]; exact .nil

#print axioms target_pair
end BitSearch.Correct.Physical
