import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Traversal.BitGate
import Stalemate.Bitboard.Traversal.BitTraversal

/-! Reduce equivalence of the entire interrupted pass to a relation on
    single nodes and their ordered successor frames. No recursive calls,
    fuel, answer bits or game traces occur in the local obligations. -/
namespace BitSearch.Correct
open Chess.Cpp
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def Fits (opt : Run) (r : Chess.Cpp.Config) (rel : Frame → Node → Prop)
    (x : Frame) (n : Node) (a : BitSearch.Acc) :=
  match inspect r n with
  | .reject => gate opt x a = Gate.stop (bump a)
  | .success => gate opt x a = Gate.stop {bump a with status:=1}
  | .branch ex sp t =>
    ∃ src dst, gate opt x a = Gate.branch ex sp src dst (bump a) ∧
      Paired (fun y m => rel y (child r n m)) (children opt x ex sp src dst)
        (Chess.Cpp.children r n ex sp t)

structure State (opt : Run) (x : Frame) (n : Node) : Prop where
  w : x.w=n.w
  dom : x.dom=n.doomed
  slack : x.slack=n.slack
  pending : x.pending=n.pending.isSome
  cm : mode opt.r.cm n.pending
  pieces : Pieces x.b n.p n.l n.pending

structure Local (opt : Run) (r : Chess.Cpp.Config) (rel : Frame → Node → Prop) : Prop where
  rates : Rates opt.r r.tg
  state : ∀ x n, rel x n → State opt x n
  later : ∀ x n, rel x n → 0 ≤ n.slack → dNeed r n ≤ n.w → 0 ≤ n.doomed →
    ∀ a : BitSearch.Acc, a.status=0 → (opt.cutoff=0 ∨ a.count < opt.cutoff) →
    Fits opt r rel x n a

variable {opt : Run} {r : Chess.Cpp.Config} {rel : Frame → Node → Prop}
    {x : Frame} {n : Node} {a : BitSearch.Acc}

theorem next_level (f : Nat) :
    x.apply (go opt f) a =
    (gate opt x a).follow (match f with
      | 0 => fun _ _ _ _ y => y
      | g+1 => fun ex sp src dst y =>
        visit (go opt g) (children opt x ex sp src dst) y) := by
  cases f with
  | zero =>
    unfold Frame.apply
    rw [go_zero]
    exact gate_eq opt x _ _
  | succ f =>
    rw [unfold_go,gate_eq]

theorem node_count (f : Nat) (live : 0 ≤ n.slack) :
    0 < (solve r f n).nodes := by
  rw [solve.eq_1]
  cases inspect r n <;> cases f <;> simp [addNode,Int.not_lt.mpr live]

theorem early (f : Nat) (rates : Rates opt.r r.tg) (state : State opt x n)
    (zero : a.status=0) (lim : opt.cutoff=0 ∨ a.count < opt.cutoff)
    (live : 0 ≤ n.slack) (bad : n.w < dNeed r n ∨ n.doomed < 0) :
    x.apply (go opt f) a = encode opt.cutoff a (solve r f n) := by
  have e : inspect r n = .reject := by
    simp only [inspect,if_neg (Int.not_lt.mpr live),if_pos bad]
  have d : BitSearch.need opt.r x.b x.pending = dNeed r n := by
    rw [state.pending]
    exact dNeed_eq rates state.pieces state.cm
  rw [solve.eq_1,e]
  simp only [if_neg (Int.not_lt.mpr live)]
  rw [encode_one zero lim]
  exact go_need (by rw [state.slack];exact live) lim (by
    rw [state.w,state.dom,d]; exact bad)

theorem simulate (data : Local opt r rel) (f : Nat) (link : rel x n)
    (zero : a.status=0) (lim : opt.cutoff=0 ∨ a.count ≤ opt.cutoff) :
    x.apply (go opt f) a = encode opt.cutoff a (solve r f n) := by
  induction f using Nat.strongRecOn generalizing x n a with
  | ind f ih =>
    have h := data.state x n link
    by_cases neg : n.slack < 0
    · have e : inspect r n = .reject := by simp [inspect,neg]
      rw [solve.eq_1,e]
      simp only [if_pos neg]
      rw [encode_zero _ zero lim]
      exact go_negative (by rw [h.slack]; exact neg)
    have live := Int.not_lt.mp neg
    by_cases ready : opt.cutoff=0 ∨ a.count < opt.cutoff
    · by_cases bad : n.w < dNeed r n ∨ n.doomed < 0
      · exact early f data.rates h zero ready live bad
      have fit := data.later x n link live (by arith) (by arith) a zero ready
      unfold Fits at fit
      rw [next_level,solve.eq_1]
      cases view : inspect r n with
      | reject =>
        rw [view] at fit
        rw [fit,if_neg neg,encode_one zero ready];rfl
      | success =>
        rw [view] at fit
        have z : ¬(opt.cutoff ≠ 0 ∧ opt.cutoff < a.count+1) := by arith
        rw [fit]
        simp only [Gate.follow,bump,encode,if_neg z];rfl
      | branch ex sp t =>
        rw [view] at fit
        obtain ⟨src,dst,branch,pairs⟩ := fit
        rw [branch]
        cases f with
        | zero => exact (encode_one zero ready).symm
        | succ d =>
          simp only [Gate.follow,encode_add]
          exact visit_eq (fun y m ok b s l => ih d (Nat.lt_succ_self _) ok s l)
            pairs (a:=bump a) zero (by unfold bump;dsimp;arith)
    · have p := node_count (r:=r) f live
      have stop : opt.cutoff≠0 ∧ opt.cutoff ≤ a.count := by arith
      have hit : opt.cutoff≠0 ∧ opt.cutoff < a.count+(solve r f n).nodes := by arith
      rw [encode,if_pos hit]
      unfold Frame.apply
      rw [go_time (by rw [h.slack];exact live) stop]
      simp [show a.count=opt.cutoff by arith]
#print axioms early
#print axioms simulate
end BitSearch.Correct
