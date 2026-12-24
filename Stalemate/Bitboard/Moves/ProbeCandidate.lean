import Stalemate.Bitboard.Moves.ProbePush
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim}
  {cfg : Config} {s t : Sq} {p : Pos} {k : Kind} {m : Chess.Move}
open Flags
theorem enemy_target (h : Aligned r x n v) (ht : t∈squares) (land : canLand n.p t=true) :
    bit (x.b.ours (1-x.c) ||| x.b.epBit) (index t) =
      ((n.p.board t).isSome || decide (n.p.ep=some t)) := by
  have c : 1-x.c=col (!n.p.turn) := by rw [h.color]; cases n.p.turn <;> rfl
  rw [bit_or,c,h.owners _ ht]
  have emp : bit x.b.epBit (index t)=decide (n.p.ep=some t) := by
    apply Bool.eq_iff_iff.mpr
    rw [epMember h _ ht,decide_eq_true_eq]
    cases n.p.ep <;> simp [eq_comm]
  rw [emp]
  simp only [canLand] at land
  cases e : n.p.board t with
  | none => simp [Chess.Groups.owns,e]
  | some a =>
    obtain ⟨d,k⟩ := a
    rw [e] at land
    cases d <;> cases turn : n.p.turn <;> simp [turn,Chess.Groups.owns,e] at land ⊢

theorem pawn_formula (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) {s t : Sq} (hs : s∈squares) (ht : t∈squares)
    (own : n.p.board s=some (n.p.turn,.pawn)) (land : canLand n.p t=true) (z : Kind)
    (lineOf : (geometry.between[index s*64+index t]! &&& (x.b.w ||| x.b.b) == 0) =
      Chess.clear n.p.board s t)
    (all : bit (x.b.w ||| x.b.b) (index t)=(n.p.board t).isSome) :
    (bit (candid x.b cfg.g x.c (x.b.ours x.c ||| x.b.ours (1-x.c))
      (x.b.ours (1-x.c) ||| x.b.epBit) (index s)) (index t) &&
     (cfg.g.between[index s*64+index t]! &&& (x.b.ours x.c ||| x.b.ours (1-x.c)) == 0)) =
      pawnOK n.p ⟨s,t,z⟩ := by
  have sides : x.b.ours x.c ||| x.b.ours (1-x.c) = (x.b.w ||| x.b.b) := by
    have side : x.c=0 ∨ x.c=1 := by rw [h.color]; split <;> simp
    rcases side with c|c
    · rw [c];rfl
    · rw [c]; exact UInt64.or_comm _ _
  have colEq : x.c=col n.p.turn := h.color
  rw [candid,sides,geo,lineOf]
  try dsimp only
  rw [(h.atPiece hs own).2.2.1,if_pos (by rfl),bit_or,bit_and,bit_not _ (square_lt ht),
    all,bit_and,enemy_target h ht land,colEq,soldierEq hs ht,hitEq hs ht]
  by_cases same : s.1=t.1
  · have no : Chess.one s.1 t.1=false := by
      rw [same]
      exact decide_eq_false fun h => Nat.succ_ne_self _ (h.elim id id)
    rw [no]
    simp only [same,decide_true,Bool.and_false,Bool.false_and,Bool.or_false,Bool.true_and]
    have inv : (!(n.p.board t).isSome)=(n.p.board t).isNone := by cases n.p.board t <;> rfl
    rw [inv,push_eq hs same,pawnOK]
    try dsimp only
    rw [if_pos same]
  · simp only [same,decide_false,Bool.false_and,Bool.false_or]
    exact hit_eq path same z
#print axioms pawn_formula
end BitSearch.Correct.Physical
