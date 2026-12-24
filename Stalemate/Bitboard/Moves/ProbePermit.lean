import Stalemate.Bitboard.Moves.ProbeAuthorise
import Stalemate.Bitboard.Identity.IdentityFlags
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x y : Frame} {n : Node} {v : Victim} {ex sp : Nat}
  {k : Kind} {cfg : Config} {t : Chess.Move} {m : BitSearch.Move}


theorem whiteCastle (h : Aligned r x n v) (ok : allowed n.p k t=true)
    (eq : Matched n m k t) (head : Header cfg r) (side : n.p.turn=true)
    (cs : isCastle k t=true) :
    permit cfg x.b x.pending m ex sp = decide (n.pending=some (short t)) := by
  have cast : castleOK n.p t=true := by
    have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    change pseudo n.p k t = true at a
    have notPawn : k≠.pawn := by rw [(castle_info ok cs).1]; decide
    simpa [pseudo,notPawn,cs] using a
  simp only [castleOK,Bool.and_eq_true] at cast
  have loc := (h.currentRook cast.1.1.1.1.2).2
  obtain ⟨_,_,_,_,org⟩ := loc_info loc
  rw [side] at org
  have atCorner : corner white (short t) ∈ origins := by cases short t <;> decide
  have id : m.castle=index (corner white (short t)) := by
    refine ((eq.fort _ (origin_id atCorner)).mpr ⟨cs,?_⟩).trans (num_white atCorner)
    rw [side]; exact org
  rw [Fast.permit,id,h.pend]
  cases pend : n.pending with
  | none => cases short t <;> rfl
  | some sh =>
    simp only [aligned_mode h head sh pend]
    cases short t <;> cases sh <;> rfl

theorem promotion_guard (eq : Matched n m k t) (a : Kind) :
    ((m.pr==6 || m.pr==pieceIndex a)) =
      (!(promotes n.p.turn k t.dst) || decide (t.promote=a)) := by
  rw [eq.promote]
  cases promotes n.p.turn k t.dst <;> cases t.promote <;> cases a <;> rfl

theorem white_guard (h : Aligned r x n v) (ok : allowed n.p k t=true)
    (eq : Matched n m k t) (bound : m.castle≤32)
    (rates : Rates cfg r.tg) (head : Header cfg r) (side : n.p.turn=true) :
    authorise cfg x ex sp m = stepOK r.tg n.p n.l n.pending ex sp k t := by
  have col : x.c=0 := by rw [h.color,side];rfl
  rw [authorise,if_pos col,stepOK,if_pos side]
  cases cs : isCastle k t with
  | true => exact whiteCastle h ok eq head side cs
  | false =>
    have occ := (moveData ok).2.2.1
    rw [side] at occ
    have hi := in_origins (q:=n.p) h.book.valid occ
    have tag := ((eq.source _ (origin_id hi)).mpr rfl).trans (num_white hi)
    have seen := (findWhite_iff h.book.valid).mpr ⟨(moveData ok).1,occ,rfl⟩
    obtain ⟨pos,kind⟩ := h.layout.alive h.book.valid hi seen
    have joint' := joint_eq (aligned_mode h head) hi
    unfold Correct.joint at joint'
    dsimp only [Fast.permit]
    rw [(fortEq h ok eq bound).mpr cs]
    simp only [bne_self_eq_false,Bool.false_eq_true,if_false,tag,h.pend,joint',pos,
      eq.dest,costAt (r:=r) (x:=x) rates hi kind (moveData ok).1,
      costAt (r:=r) (x:=x) rates hi kind (moveData ok).2.1]
    cases tgt : r.tg (n.l t.src).origin with
    | none =>
      have miss := rates.missing _ hi tgt
      have hsp : (sp != 0) = decide (0<sp) := by apply Bool.eq_iff_iff.mpr; simp [Nat.pos_iff_ne_zero]
      simp only [miss,beq_self_eq_true,Bool.or_true,Bool.true_or,Bool.and_true,if_true,hsp]
    | some a =>
      obtain ⟨hs,tar,key⟩ := rates.targets _ hi _ tgt
      have present : (cfg.tar[index (n.l t.src).origin]! == 64)=false := by
        simp [tar,Nat.ne_of_lt (square_lt hs)]
      replace present : (index a.square == 64)=false := by rw [←tar]; exact present
      simp only [present,Bool.and_assoc,Bool.or_false,Bool.false_eq_true,if_false,key,promotion_guard eq,
        tar,show (index t.src == index a.square)=decide (t.src=a.square) by
          apply Bool.eq_iff_iff.mpr; simp [index_eq (moveData ok).1 hs]]
#print axioms white_guard
end BitSearch.Correct.Physical
