import Stalemate.Search.Reference.SearchVictims
namespace Chess.Cpp
open Ledger Kind Groups

variable {r : Config} {n : Node} {q : Pos} {out : Labels} {k : Kind} {m : Move}
  {ms : List Move} {c : Side} {w a delta : Nat}

theorem clock_bound (ok : allowed n.p k m = true) (rest : Trace 5 (after n.p k m)
      (record 5 n.p n.l k m) ms q out) (good : Valid 5 n.p.board n.l)
    (turn : q.turn=white) (r : Config)
    (wc : (m::ms).length/2 ≤ n.w) (ac : ((m::ms).length+1)/2 ≤ n.a) :
    timeLeft n=true ∧ ms.length/2 ≤ (advance r n k m).w ∧
      (ms.length+1)/2 ≤ (advance r n k m).a := by
  have par := (history (.cons ok rest) good turn).2.1
  cases h : n.p.turn <;>
    simp [timeLeft,advance,h,white] at par wc ac ⊢ <;> arith

theorem step_mono {tg : Targets} {p : Pos} {l : Labels} {pending : Option Bool}
    {x y z t : Nat} (ex : x ≤ y) (sp : z ≤ t)
    (safe : sourceOK tg p l pending x k m=true ∧ stepOK tg p l pending x z k m=true) :
    sourceOK tg p l pending y k m=true ∧ stepOK tg p l pending y t k m=true := by
  constructor
  · have h := safe.1
    simp only [sourceOK,Bool.or_eq_true,decide_eq_true_eq] at h ⊢
    rcases h with ((a|a)|a)|a
    · exact .inl (.inl (.inl a))
    · exact .inl (.inl (.inr (by arith)))
    · exact .inl (.inr a)
    · exact .inr a
  · have h := safe.2
    unfold stepOK at h ⊢
    dsimp only at h ⊢
    split at h <;> rename_i side
    · rw [if_pos side]
      split at h <;> rename_i castle
      · rwa [if_pos castle]
      · rw [if_neg castle]
        cases req : tg (l m.src).origin with
        | none =>
          simp only [req,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
          exact ⟨h.1,by arith⟩
        | some u =>
          simp only [req,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h ⊢
          refine ⟨h.1,h.2.1,?_⟩
          rcases h.2.2 with a|a
          · exact .inl a
          · exact .inr (by arith)
    · rwa [if_neg side]

theorem Plans.victim_bound
    (pl : Plans r.castle {start with turn:=c} birth ms q out)
    (turn : q.turn=white) (named : AllNamed r.tg q out)
    (clock : ms.length/2 ≤ w-delta)
    (spent : (w-delta:Nat) ≤ mass 5 .labor q.board out + (r.extra-delta)) :
    (sumConsumes r.tg (root r c w a delta).p (root r c w a delta).l ms : Int) ≤
      (root r c w a delta).doomed := by
  have h := pl.labor_budget (initial_valid _) turn r.tg
  rw [labor_zero,labor_final named] at h
  dsimp only [root] at h ⊢
  arith
end Chess.Cpp
