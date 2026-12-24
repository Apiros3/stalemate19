import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Moves.ProbeFields
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x y : Frame} {n : Node} {v : Victim} {ex sp : Nat}
  {k : Kind} {cfg : Config} {t : Chess.Move} {m : BitSearch.Move}


theorem whiteTags (h : Aligned r x n v) (ok : allowed n.p k t=true)
    (eq : Matched n m k t) (bound : m.castle≤32)
    (rates : Rates cfg r.tg) (side : n.p.turn=true) :
    nextPay cfg x.c m = consumes r.tg n.p n.l k t ∧
    (decide (m.id<8) || cfg.kind[m.id]! != 5 || cfg.tar[m.id]! == 64) =
       !(keep r.tg n.l t.src) := by
  have occ := (moveData ok).2.2.1
  rw [side] at occ
  have mem := in_origins (q:=n.p) h.book.valid occ
  have tag := ((eq.source _ (origin_id mem)).mpr rfl).trans (num_white mem)
  have cs : (m.castle==32) = !(isCastle k t) := by
    apply Bool.eq_iff_iff.mpr
    simp [fortEq h ok eq bound]
  cases tgt : r.tg (n.l t.src).origin with
  | none =>
    have miss := rates.missing _ mem tgt
    cases cast : isCastle k t <;>
      simp [nextPay,h.color,side,Fast.payment,cs,cast,consumes,tag,miss,keep,tgt]
  | some a =>
    obtain ⟨hs,tar,ki⟩ := rates.targets _ mem _ tgt
    have ne : index a.square ≠ 64 := Nat.ne_of_lt (square_lt hs)
    have rc := code_bounds mem
    have low : decide (index (n.l t.src).origin < 8)=
        !decide ((n.l t.src).origin.2=1) := by
      apply Bool.eq_iff_iff.mpr
      simp [index]; arith
    have pawn : (pieceIndex a.kind != 5) = !decide (a.kind=.pawn) := by
      cases a.kind <;> rfl
    simp [nextPay,h.color,side,Fast.payment,cs,consumes,tag,tar,ki,ne,keep,tgt,low,pawn]

theorem whitePrice (h : Aligned r x n v) (ok : allowed n.p k t=true)
    (eq : Matched n m k t) (bound : m.cap≤32)
    (weights : Weights cfg r) (side : n.p.turn=true)
    (tag : (decide (m.id<8) || cfg.kind[m.id]! != 5 || cfg.tar[m.id]! == 64) =
       !(keep r.tg n.l t.src)) :
    nextW cfg x.b m x.slack = n.slack + change r n k t := by
  rw [nextW,tag,h.slack]
  rcases enemy_only ok with empty|⟨z,occ⟩
  · have cap := takenEmpty eq bound empty
    simp [cap,change,side,discarded,empty]
  · obtain ⟨hs,_,lt,loc,kind⟩ := takenFields h ok eq occ
    rw [loc,kind,weights _ _ hs]
    cases hd : keep r.tg n.l t.src <;> simp [lt,change,side,discarded,occ,hd] <;> arith

theorem blackPay (h : Aligned r x n v) (ok : allowed n.p k t=true)
    (eq : Matched n m k t) (bound : m.cap≤32)
    (rates : Rates cfg r.tg) (side : n.p.turn=false)
    (missing : m.cap<32 → cfg.tar[m.cap]! = 64) :
    (if m.cap==32 then 2 else x.b.paid m.cap) = pay n k t := by
  rcases enemy_only ok with empty|⟨z,occ⟩
  · simp [takenEmpty eq bound empty,pay,empty]
  · rw [side] at occ
    obtain ⟨hs,key,lt,_⟩ := takenFields h ok eq occ
    have mem := in_origins (q:=n.p) h.book.valid occ
    have tag := key.trans (num_white mem)
    have loc := loc_at (n:=n) h.book.valid hs occ rfl
    have absent : r.tg (n.l (victim n.p k t)).origin=none := by
      cases tg : r.tg (n.l (victim n.p k t)).origin with
      | none => rfl
      | some a =>
        obtain ⟨sq,tar,_⟩ := rates.targets _ mem _ tg
        have bad := missing lt
        rw [tag,tar] at bad
        exact False.elim ((Nat.ne_of_lt (square_lt sq)) bad)
    rw [if_neg (by simp [Nat.ne_of_lt lt]),tag,h.layout.paid _ mem,movedDigit,loc]
    simp [h.book.charges _ _ occ,tally,absent,pay,occ,white]

end BitSearch.Correct.Physical
