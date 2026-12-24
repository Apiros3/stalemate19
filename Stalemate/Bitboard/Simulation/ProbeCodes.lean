import Stalemate.Bitboard.Simulation.ProbeMirror
import Stalemate.Bitboard.Moves.ProbePush
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger Chess.Groups BitSearch.Fast
set_option maxHeartbeats 1000000
set_option maxRecDepth 35000

variable {cfg : Config} {x : Frame} {n : Node} {r : Chess.Cpp.Config}
  {v : Victim} {s t : Sq} {z k : Kind} {src dst : U}

theorem capture_square (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) (hs : s∈squares) (ht : t∈squares)
    (own : n.p.board s=some (n.p.turn,k)) (land : canLand n.p t=true)
    (go : motion n.p k s t=true) (z : Kind) :
    regCap x.b (index s) (index t)=x.b.who (index (victim n.p k ⟨s,t,z⟩)) := by
  rw [regCap,(h.atPiece hs own).2.2.1]
  by_cases pawn : k=.pawn
  · subst k
    rw [pawn_capture path h geo hs ht own land z go]
    rfl
  · have f : pieceIndex k≠5 := by cases k <;> simp_all [pieceIndex]
    simp [f,victim,takeEP,pawn]

theorem promotion_bits (h : Aligned r x n v) (hs : s∈squares) (ht : t∈squares)
    (own : n.p.board s=some (n.p.turn,k)) (go : motion n.p k s t=true) :
    ascends x.b (index s) (index t)=promotes n.p.turn k t := by
  rw [ascends,(h.atPiece hs own).2.2.1]
  exact ascends_iff hs ht go

theorem mirror_lists (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) (hs : s∈squares) (ht : t∈squares)
    (own : n.p.board s=some (n.p.turn,asKind n.p s)) (land : canLand n.p t=true)
    (go : motion n.p (asKind n.p s) s t=true)
    (aim : bit (shots x.b cfg.g x.c dst (index s)) (index t)=true)
    (jump : unobstructed x.b cfg.g x.c (index s) (index t)=true) :
    Correct.Paired (Mirrors cfg.g x n) (prints x.b (index s) (index t)) (basicList n.p s t) := by
  have color : bit (x.b.ours x.c) (index s)=true := by
    rw [show x.c=Flags.col n.p.turn from h.color,h.owners n.p.turn hs]
    simp [owns,own]
  have ps := promotion_bits h hs ht own go
  let mark := fun z => if promotes n.p.turn (asKind n.p s) t then pieceIndex z else 6
  have one (z : Kind) (hz : z∈promoteList n.p.turn (asKind n.p s) t) :
      Mirrors cfg.g x n (regularMove x.b (index s) (index t) (mark z)) ⟨s,t,z⟩ := by
    refine ⟨issued_regular (square_index_bound hs) (square_index_bound ht) color aim jump ?_,
      matched_regular h hs ht own go (capture_square path h geo hs ht own land go z)⟩
    rw [ps]
    unfold promoteList at hz
    unfold mark
    split at hz
    · next promoted =>
      rw [if_pos promoted,if_pos promoted]
      cases z <;> simp_all [pieceIndex]
    · next no => rw [if_neg no,if_neg no]
  rw [prints,ps,basicList]
  unfold mark promoteList at one
  unfold promoteList
  cases promo : promotes n.p.turn (asKind n.p s) t with
  | true =>
    rw [promo] at one
    exact .cons (one .queen (by decide)) (.cons (one .rook (by decide))
      (.cons (one .bishop (by decide)) (.cons (one .knight (by decide)) .nil)))
  | false =>
    rw [promo] at one
    exact .cons (one .queen (by decide)) .nil

#print axioms mirror_lists
end BitSearch.Correct.Physical
