import Stalemate.Bitboard.Moves.ProbePermit
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x y : Frame} {n : Node} {v : Victim} {ex sp : Nat}
  {k : Kind} {cfg : Config} {t : Chess.Move} {m : BitSearch.Move}


theorem accept_guard (h : Aligned r x n v) (ok : allowed n.p k t=true)
    (eq : Matched n m k t) (issued : Issued cfg.g x.b x.c m)
    (rates : Rates cfg r.tg) (head : Header cfg r) (weights : Weights cfg r) :
    (authorise cfg x ex sp m && decide (0≤slope cfg x m)) =
    (stepOK r.tg n.p n.l n.pending ex sp k t && decide (0≤n.slack + change r n k t)) := by
  have side : x.c=0 ∨ x.c=1 := by rw [h.color]; split <;> simp
  obtain ⟨cap,cs⟩ := bounds h.whole side issued
  cases turn : n.p.turn with
  | false =>
    have col : x.c=1 := by rw [h.color,turn];rfl
    have same := black_guard (ex:=ex) (sp:=sp) h ok eq cap rates turn
    cases chk : authorise cfg x ex sp m with
    | false => rw [←same,chk];rfl
    | true =>
      have miss : m.cap<32 → cfg.tar[m.cap]! = 64 := by
        intro lt
        simpa [authorise,col,lt] using chk
      have price := blackPrice h ok eq cs weights turn (blackPay h ok eq cap rates turn miss)
      rw [←same,chk,slope,if_neg (by omega),price]
  | true =>
    obtain ⟨_,tag⟩ := whiteTags h ok eq cs rates turn
    rw [white_guard h ok eq cs rates head turn,slope,if_pos (by rw [h.color,turn];rfl),
      whitePrice h ok eq cap weights turn tag]

/-- The only geometric premise here is an attack query on the resulting board.
    When it fails the king-safety rule, neither child is accepted. -/
theorem attempt_iff (_path : History cfg r x n) (h : Aligned r x n v)
    (_geo : cfg.g=BitSearch.geometry) (rates : Rates cfg r.tg)
    (head : Header cfg r) (weights : Weights cfg r)
    (pre : provisional n.p (asKind n.p t.src) t=true)
    (same : Mirrors cfg.g x n m t) (ex sp : Nat)
    (check : ∀ pay : Nat, (x.b.make m pay).check cfg.g x.c =
      Chess.attacked (Chess.after n.p (asKind n.p t.src) t).board n.p.turn
        ((Chess.after n.p (asKind n.p t.src) t).royal n.p.turn)) :
    (attempt ⟨cfg,false,0⟩ x ex sp m).isSome =
      (stepOK r.tg n.p n.l n.pending ex sp (asKind n.p t.src) t &&
       decide (0 ≤ n.slack + change r n (asKind n.p t.src) t) &&
       allowed n.p (asKind n.p t.src) t) := by
  have side : x.c=0 ∨ x.c=1 := by rw [h.color]; split <;> simp
  have flag : allowed n.p (asKind n.p t.src) t =
      !((x.b.make m (nextPay cfg x.c m)).check cfg.g x.c) := by
    rw [check]
    change (provisional _ _ _ && _)=_
    rw [pre,Bool.true_and]
  rw [attempt_view side,←flag]
  cases ok : allowed n.p (asKind n.p t.src) t
  · simp
  · rw [accept_guard h ok same.2 same.1 rates head weights]
#print axioms attempt_iff
end BitSearch.Correct.Physical
