import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Traversal.BitFileCheck
/-! Preserve the actual recursive simulation under direct equality of the
travel charge. If a rook is lost while castling is pending the right is
broken and both evaluators reject before using any individual charge. -/
namespace BitSearch.Correct.Physical
open Chess.Cpp
set_option maxHeartbeats 1350000
set_option maxRecDepth 20000

structure Scalar (cfg : Config) (r : Chess.Cpp.Config) (x : Frame) (n : Node) : Prop where
  w : x.w=n.w
  dom : x.dom=n.doomed
  slack : x.slack=n.slack
  need : BitSearch.need cfg x.b x.pending = dNeed r n

structure Direct (opt : Run) (r : Chess.Cpp.Config) (rel : Frame → Node → Prop) : Prop where
  state : ∀ x n, rel x n → Scalar opt.r r x n
  later : ∀ x n, rel x n → 0 ≤ n.slack → dNeed r n ≤ n.w → 0 ≤ n.doomed →
    ∀ a : BitSearch.Acc, a.status=0 → (opt.cutoff=0 ∨ a.count < opt.cutoff) →
    Fits opt r rel x n a

variable {opt : Run} {r : Chess.Cpp.Config} {rel : Frame → Node → Prop}
    {x : Frame} {n : Node} {a : BitSearch.Acc}

theorem early (f : Nat) (state : Scalar opt.r r x n)
    (zero : a.status=0) (lim : opt.cutoff=0 ∨ a.count < opt.cutoff)
    (live : 0 ≤ n.slack) (bad : n.w < dNeed r n ∨ n.doomed < 0) :
    x.apply (go opt f) a = encode opt.cutoff a (solve r f n) := by
  have e : inspect r n = .reject := by
    simp only [inspect,if_neg (Int.not_lt.mpr live),if_pos bad]
  have d := state.need
  rw [solve.eq_1,e]
  simp only [if_neg (Int.not_lt.mpr live)]
  rw [encode_one zero lim]
  exact go_need (by rw [state.slack];exact live) lim (by
    rw [state.w,state.dom,d]; exact bad)

theorem plain (data : Direct opt r rel) (f : Nat) (link : rel x n)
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
      · exact Physical.early f h zero ready live bad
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

variable {cfg : Config}
theorem root_eq {l : Nat} (law : Direct ⟨cfg,false,l⟩ r rel)
    {c : Chess.Side} {w a : Nat} (beg : Begin cfg r rel c w a)
    {prior : Nat} (lim : l=0 ∨ prior ≤ l) :
    BitSearch.root ⟨cfg,false,l⟩ (if c then 0 else 1) w a prior =
      encode l ⟨0,prior,#[]⟩ (search r (Chess.Cpp.root r c w a 0)) :=
  plain (a:=⟨0,prior,#[]⟩) law (w+a) beg rfl lim

attribute [local irreducible] BitSearch.root search Chess.Cpp.root

theorem odd (law : Direct ⟨cfg,false,0⟩ r rel)
    (first : Begin cfg r rel Chess.black 8 9) (second : Begin cfg r rel Chess.white 8 8) (prior : Nat) :
    BitSearch.run cfg 17 false prior = pair (Indexed.run r 17) := by
  rw [Indexed.run_eq]
  let b := Chess.Cpp.root r Chess.black 8 9 0
  let w := Chess.Cpp.root r Chess.white 8 8 0
  let opt := Run.mk cfg false 0
  simp only [BitSearch.run,Chess.Cpp.run, show (17==18)=false by rfl,show (17!=18)=true by decide,Bool.true_and, Bool.false_and, if_false, if_true, Bool.false_eq_true,show ¬17=18 by decide]
  change (let u := BitSearch.root opt 1 8 9 prior
          let z := if u.status == 0 then BitSearch.root opt 0 8 8 u.count else u
          (z.status,z.count-prior)) =
    pair (orElseRun (search r b) (fun _ => search r w))
  have left : BitSearch.root opt 1 8 9 prior =
      encode 0 ⟨0,prior,#[]⟩ (search r b) := Physical.root_eq (prior:=prior) law first (.inl rfl)
  have right (q : Nat) : BitSearch.root opt 0 8 8 q =
      encode 0 ⟨0,q,#[]⟩ (search r w) := Physical.root_eq (prior:=q) law second (.inl rfl)
  simp only [left,right,encode,ne_eq,not_true_eq_false,false_and,if_false,pair,orElseRun]
  cases status : (search r b).found <;> simp [status,Nat.add_assoc,Nat.add_sub_cancel_left]

theorem even_first (law : Direct ⟨cfg,false,1500000⟩ r rel)
    (beg : Begin cfg r rel Chess.white 9 9) {prior : Nat} (bound : prior ≤ 1500000) :
    BitSearch.run cfg 18 false prior =
      let ans := Indexed.run r 18
      if 1500000 < prior + ans.nodes then (2,1500000-prior) else pair ans := by
  rw [Indexed.run_eq]
  let n := Chess.Cpp.root r Chess.white 9 9 0
  let opt := Run.mk cfg false 1500000
  simp only [BitSearch.run, Chess.Cpp.run, show (18==18)=true by rfl,show (18!=18)=false by decide,Bool.not_false,Bool.true_and,Bool.false_and,if_true,Bool.false_eq_true,if_false]
  change (let u := BitSearch.root opt 0 9 9 prior
          (u.status,u.count-prior)) =
    if 1500000 < prior + (search r n).nodes then (2,1500000-prior) else pair (search r n)
  have start : BitSearch.root opt 0 9 9 prior = encode 1500000 ⟨0,prior,#[]⟩ (search r n) :=
    Physical.root_eq (prior:=prior) law beg (.inr bound)
  simp only [start,encode,show 1500000 ≠ 0 by decide,true_and]
  by_cases hx : 1500000 < prior + (search r n).nodes
  · rw [if_pos hx]; simp [hx]
  · simp [hx,pair,Nat.add_sub_cancel_left]

theorem even_cut (law : Direct ⟨cfg,false,1500000⟩ r rel)
    (beg : Begin cfg r rel Chess.white 9 9) {prior : Nat} (bound : prior ≤ 1500000) :
    decode (BitSearch.run cfg 18 false prior) =
      MemoDFS.earlyRun r 18 (1500000-prior) := by
  rw [Physical.even_first law beg bound,MemoDFS.earlyRun_cut,Indexed.run_eq]
  generalize Chess.Cpp.run r 18 = result
  cases result with
  | mk found count =>
    by_cases x : 1500000 < prior + count
    · have nx : ¬count ≤ 1500000-prior := by arith
      simp [x,nx,MemoDFS.cut,decode]
    · have nx : count ≤ 1500000-prior := by arith
      cases found <;> simp [x,nx,MemoDFS.cut,decode,pair]


#print axioms plain
#print axioms odd
#print axioms even_cut
end BitSearch.Correct.Physical
