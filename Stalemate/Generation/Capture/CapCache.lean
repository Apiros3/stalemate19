import Stalemate.Generation.Capture.CapTables
import Stalemate.Generation.Capture.CapMemo

namespace Chess.Post.Capture
open Ledger Cpp Kind

/-! Each of the 16 initial columns is computed once per row. The promotion
    stage reads the eight cached pawn columns. Fall back to evaluation
    outside the ordinary tag domain, making the equality unconditional. -/
structure Cache (α : Type) where
  lookup : α → Wave.Labels

def lookup {α : Type} [DecidableEq α] (onMiss : α → Wave.Labels) (a : α) :
    List (α × Wave.Labels) → Wave.Labels
  | [] => onMiss a
  | (x,d)::xs => if x=a then d else lookup onMiss a xs

@[noinline] def memo {α : Type} [DecidableEq α] (xs : List α) (price : α → Wave.Box) :
    Cache α :=
  let entries := xs.map fun x => (x,(price x).run)
  ⟨fun a => lookup (fun x => (price x).run) a entries⟩

theorem memo_eq {α : Type} [DecidableEq α] (xs : List α) (price : α → Wave.Box) :
    (memo xs price).lookup = fun a => (price a).run := by
  funext a
  simp only [memo]
  induction xs with
  | nil => rfl
  | cons x xs tail =>
    rw [List.map_cons,lookup]
    split
    · next eq => rw [eq]
    · exact tail

def keys := origins.map fun o => (if o.2=1 then pawn else baseKind o.1,o.1)

@[noinline] def assembled (f : Surface) (old : Cache (Kind × Nat)) : Metric :=
  let start := fun s : Sq => if s.2=0 then
    Wave.best (fun i => old.lookup (pawn,i) s) files Wave.top else Wave.top
  let fresh := memo [queen,rook,bishop,knight] (fun k => Wave.quick (arc f k) start)
  { metric f with cost := fun s k a =>
      match a with
      | none => if k=king ∨ k=pawn then Wave.top else fresh.lookup k s
      | some o => if k=pawn ∧ (s.2=0 ∨ o.2≠1 ∨ 8≤o.1) then Wave.top
                  else old.lookup (k,o.1) s }

def fastMetric (f : Surface) : Metric :=
  let old := memo keys (fun j => Wave.quick (arc f j.1) (seed j.1 j.2))
  assembled f old

theorem fastMetric_eq (f : Surface) : fastMetric f=metric f := by
  simp only [fastMetric,assembled,memo_eq,Wave.quick_eq]
  unfold metric
  congr 1

#print axioms fastMetric_eq
end Chess.Post.Capture
