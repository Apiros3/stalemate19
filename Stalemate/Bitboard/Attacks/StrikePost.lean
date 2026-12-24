import Stalemate.Bitboard.Attacks.StrikeAfter
import Stalemate.Bitboard.Attacks.StrikeAttack
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast Flags
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim} {cfg : Config}
  {m : BitSearch.Move} {t : Chess.Move} {k : Kind}

theorem Aligned.afterKingAt (h : Aligned r x n v) (pre : provisional n.p k t=true)
    (eq : Matched n m k t) (safe : Site.Safe x.b m x.c) (pay : Nat) :
    (x.b.make m pay).pos (col n.p.turn*16+4)=index ((Chess.after n.p k t).royal n.p.turn) ∧
      (Chess.after n.p k t).royal n.p.turn∈squares := by
  have king := (h.approach pre eq).2.2.2
  have lo : col n.p.turn*16+4<32 := by cases n.p.turn <;> decide
  have royal : Site.roy (col n.p.turn*16+4)=true := by cases n.p.turn <;> rfl
  have alive : m.cap≠col n.p.turn*16+4 := by
    intro cap
    have nc := (safe.taken (by rw [cap];exact lo)).2.2.1
    rw [cap,royal] at nc;contradiction
  have unique : m.castle≠col n.p.turn*16+4 := by
    intro joint
    have nr := (safe.rook (by rw [joint];exact lo)).2.2
    rw [joint,royal] at nr;contradiction
  rw [safe.posEdit pay lo,if_neg unique,if_neg alive]
  by_cases move : k=.king
  · rw [if_pos (king.mpr move),eq.dest]
    simp [Chess.after,move,(prefields pre).2.1]
  · rw [if_neg (fun q => move (king.mp q))]
    simpa [Chess.after,move] using h.kingAt n.p.turn

theorem Aligned.afterCheck (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) (pre : provisional n.p (asKind n.p t.src) t=true)
    (same : Mirrors cfg.g x n m t) (pay : Nat) :
    (x.b.make m pay).check cfg.g x.c =
      Chess.attacked (Chess.after n.p (asKind n.p t.src) t).board n.p.turn
        ((Chess.after n.p (asKind n.p t.src) t).royal n.p.turn) := by
  have tables : Site.grid cfg.g=true := geo.symm ▸ Site.Table.checked
  obtain ⟨rich,side⟩ := path.layers geo
  have safe := h.whole.safe side tables same.1
  have next := rich.update side tables same.1 pay
  have pal := render next (fun _ hs => h.afterMan pre same.2 safe pay hs)
  obtain ⟨pos,inside⟩ := h.afterKingAt pre same.2 safe pay
  have color : x.c=col n.p.turn := h.color
  rw [BitSearch.Board.check,color,pos,geo]
  exact pal.attackEq inside n.p.turn

theorem Aligned.rejectEq (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) (pre : provisional n.p (asKind n.p t.src) t=true)
    (same : Mirrors cfg.g x n m t) (pay : Nat) :
    (x.b.make m pay).check cfg.g x.c = !(allowed n.p (asKind n.p t.src) t) := by
  rw [afterCheck path h geo pre same pay,allowed]
  unfold provisional at pre
  rw [pre,Bool.true_and,Bool.not_not]

#print axioms Aligned.afterCheck
#print axioms Aligned.rejectEq
end BitSearch.Correct.Physical
