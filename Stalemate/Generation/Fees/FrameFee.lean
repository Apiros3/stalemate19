import Stalemate.Generation.Frames.FrameOffer
import Stalemate.Search.Reserve.ReserveFast
/-! Share the normal unmodified survivor table across budget probes.
    The final sentinel budget is still tested. Its result matters for
    the original affordable list even if later checks discard that row. -/
namespace Chess.Generator.Scan.Rapid
open Chess.Kind Chess.Ledger Chess.Endpoint Chess.Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp
open Chess.Cpp.Victim
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

private def firstResult (test : Nat → Bool) : Nat → Nat → List Nat
  | 0, used => if test used then [used] else []
  | fuel+1, used => if test used then [used] else firstResult test fuel (used+1)

private theorem firstResult_eq (test : Nat → Bool) (fuel used : Nat) :
    firstResult test fuel used =
      (let u := first test fuel used; if test u then [u] else []) := by
  induction fuel generalizing used with
  | zero => rfl
  | succ n ih =>
    cases e : test used <;> simp only [firstResult,first,e,Bool.false_eq_true,if_true,if_false,ih]

@[noinline] private def budgets (w : Exec.Fast.Work) (limit : Nat) :=
  let zero := Thunk.mk fun _ => w.table 0
  let probe := fun e => w.tryMore e (if e=0 then zero.get else w.table e)
  let test := Survivor.run (mask (optional w.cs w.tg)) (forced w.cs w.tg) probe
  firstResult test (limit+1) 0

private theorem budgets_eq (w : Exec.Fast.Work) (limit : Nat) :
    budgets w limit =
      let probe := Exec.memoPlay w.cs w.q w.l w.tg
      let test := Survivor.run (mask (optional w.cs w.tg)) (forced w.cs w.tg) probe
      let u := first test (limit+1) 0
      if test u then [u] else [] := by
  have same (e : Nat) :
      (if e=0 then (Thunk.mk fun _ => w.table 0).get else w.table e)=w.table e := by
    split
    · subst e; rfl
    · rfl
  simp only [budgets,same,Exec.Fast.Work.more_eq,firstResult_eq]

@[noinline] def fastAffordable (cs : Option Bool) (q : Pos) (l : Labels) (maxCost : Nat) : List Nat :=
  let p := {q with board := (Exec.cache q.board).run}
  let r := (Exec.cache l).run
  if Exec.initOK (Exec.Fast.blank cs) p r then
    budgets ⟨cs,p,r,(Exec.cache (actual p r)).run⟩ maxCost
  else []

theorem fastAffordable_eq (cs : Option Bool) (q : Pos) (l : Labels) (maxCost : Nat) :
    fastAffordable cs q l maxCost=affordable cs q l maxCost := by
  simp only [fastAffordable,affordable,budgets_eq,Exec.Fast.blank_eq]
  split
  · next yes => rw [yes,Bool.true_and]
  · next no => rw [Bool.eq_false_iff.mpr no,Bool.false_and];rfl

def fastFee (x : Run) (n : Nat) (cs : Option Bool) (sub : List Sq)
    (db : DecidablePred (block x.s sub)) (dr : DecidablePred (requested x.s sub)) : List Nat :=
  (Chess.Cpp.alternatives (filing x sub n cs 0 db dr)).flatMap fun xs =>
    let tg := rowTargets xs
    fastAffordable cs (position tg) (identities tg) x.s.w

theorem fastFee_eq (x : Run) (n : Nat) (cs : Option Bool) (sub : List Sq)
    (db : DecidablePred (block x.s sub)) (dr : DecidablePred (requested x.s sub)) :
    fastFee x n cs sub db dr=fee x n cs sub db dr := by
  simp only [fastFee,fastAffordable_eq,fee]

#print axioms fastFee_eq
end Chess.Generator.Scan.Rapid
