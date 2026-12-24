import Stalemate.Search.Memo.MemoKey
import Stalemate.Search.Reference.SearchSetup

/-! The first, uncached pass can stop when the node budget is exhausted.
    An interruption has its own constructor (none), so it cannot serve as
    evidence of failure. The count excludes negative-slack rejections. -/
namespace Chess.Cpp.MemoDFS
open Ledger Groups

def cut (q : Nat) (a : Answer) : Option Answer :=
  if a.nodes ≤ q then some a else none

def resume (q : Nat) (first : Option Answer) (second : Nat → Option Answer) : Option Answer :=
  match first with
  | none => none
  | some a =>
    if a.found then some a else
      (second (q-a.nodes)).map fun b => ⟨b.found,a.nodes+b.nodes⟩

theorem resume_cut (a b : Answer) (q : Nat) :
    resume q (cut q a) (fun k => cut k b) = cut q (orElseRun a (fun _ => b)) := by
  cases side : a.found
  · simp only [resume,cut,orElseRun,side,Bool.false_eq_true,if_false]
    by_cases ha : a.nodes ≤ q
    · by_cases hb : b.nodes ≤ q-a.nodes
      · simp [ha,hb,show a.nodes+b.nodes ≤ q by omega,side]
      · simp [ha,hb,show ¬a.nodes+b.nodes ≤ q by omega,side]
    · simp [ha,show ¬a.nodes+b.nodes ≤ q by omega]
  · simp only [resume,cut,orElseRun,side,if_true]
    by_cases h : a.nodes ≤ q <;> simp [h,side]

def shortVisit (next : Move → Nat → Option Answer) : List Move → Nat → Option Answer
  | [],_ => some ⟨false,0⟩
  | m::ms,q => resume q (next m q) (shortVisit next ms)

theorem shortVisit_cut (next : Move → Nat → Option Answer) (ans : Move → Answer)
    (eq : ∀ m q, next m q = cut q (ans m)) (xs : List Move) (q : Nat) :
    shortVisit next xs q = cut q (visit ans xs) := by
  induction xs generalizing q with
  | nil => simp [cut,shortVisit,visit]
  | cons m ms ih =>
    rw [shortVisit,eq,show shortVisit next ms=(fun k => cut k (visit ans ms)) from funext ih,
      resume_cut]
    rfl

def interrupted (r : Config) : Nat → Node → Nat → Option Answer
  | fuel,n,q =>
    if n.slack < 0 then some ⟨false,0⟩ else
    if q=0 then none else
      match inspect r n with
      | .reject => some ⟨false,1⟩
      | .success => some ⟨true,1⟩
      | .branch ex sp t =>
        match fuel with
        | 0 => some ⟨false,1⟩
        | d+1 => (shortVisit (fun m => interrupted r d (child r n m))
              (children r n ex sp t) (q-1)).map addNode
termination_by fuel => fuel

private theorem exhausted {r : Config} {n : Node} (fuel : Nat) (neg : n.slack < 0) (q : Nat) :
    cut q (solve r fuel n) = some ⟨false,0⟩ := by
  have rej : inspect r n=.reject := by simp [inspect,neg]
  rw [solve.eq_1,rej]
  simp [cut,neg]

private theorem add_cut (q : Nat) (a : Answer) :
    (cut q a).map addNode = cut (q+1) (addNode a) := by
  simp [cut,addNode]

theorem interrupted_cut (r : Config) (fuel : Nat) (n : Node) (q : Nat) :
    interrupted r fuel n q = cut q (solve r fuel n) := by
  induction fuel generalizing n q with
  | zero =>
    rw [interrupted.eq_1]
    by_cases neg : n.slack<0
    · rw [if_pos neg,exhausted _ neg]
    rw [if_neg neg,solve.eq_1]
    cases q <;> cases inspect r n <;> simp [cut,neg]
  | succ d ih =>
    rw [interrupted.eq_1]
    by_cases neg : n.slack<0
    · rw [if_pos neg,exhausted _ neg]
    rw [if_neg neg,solve.eq_1]
    cases q with
    | zero => cases inspect r n <;> simp [cut,neg,addNode]
    | succ q =>
      cases inspect r n with
      | reject | success => simp [cut,neg]
      | branch ex sp t =>
        simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
        rw [shortVisit_cut _ (fun m => solve r d (child r n m))
          (fun m k => ih (child r n m) k),add_cut]

def earlyRun (r : Config) (plies q : Nat) : Option Answer :=
  let go := fun (n : Node) => interrupted r n.rank n
  if plies=18 then go (root r white 9 9 0) q else
    resume q (go (root r black (plies/2) ((plies+1)/2)
      (if plies%2=0 then 1 else 0)) q) (go (root r white (plies/2) (plies/2) 0))

theorem earlyRun_cut (r : Config) (plies q : Nat) :
    earlyRun r plies q = cut q (run r plies) := by
  unfold earlyRun run
  dsimp only
  split
  · exact interrupted_cut _ _ _ _
  · rw [interrupted_cut]
    have eq (n : Node) : interrupted r n.rank n = fun k => cut k (search r n) :=
      funext (interrupted_cut r n.rank n)
    rw [eq,resume_cut]; rfl

def earlyList (pot : Array Int → Potential) (plies : Nat) :
    List (Array Int) → Nat → Option Answer
  | [],_ => some ⟨false,0⟩
  | x::xs,q => resume q (earlyRun (fromInput x (pot x)) plies q) (earlyList pot plies xs)

theorem earlyList_cut (pot : Array Int → Potential) (plies : Nat)
    (xs : List (Array Int)) (q : Nat) :
    earlyList pot plies xs q=cut q (evaluate.loop pot plies xs) := by
  induction xs generalizing q with
  | nil => simp [earlyList,evaluate.loop,cut]
  | cons x xs ih =>
    rw [earlyList,earlyRun_cut,show earlyList pot plies xs =
      (fun k => cut k (evaluate.loop pot plies xs)) from funext ih,resume_cut,evaluate.loop]

#print axioms earlyList_cut
end Chess.Cpp.MemoDFS
