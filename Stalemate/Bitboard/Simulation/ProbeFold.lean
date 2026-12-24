import Stalemate.Bitboard.Simulation.ProbeGate
import Stalemate.Bitboard.Simulation.ProbePlain

/-! A cache hit needs only imply equal answers. Cache misses are harmless
    even when the stored bytes distinguish more states than the model. -/
namespace BitSearch.Correct.Physical
open Chess.Cpp
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {cfg : Config} {r : Chess.Cpp.Config} {rel : Frame → Node → Prop}
    {x : Frame} {n : Node} {a : BitSearch.Acc} {d : Nat}

def Answered (r : Chess.Cpp.Config) (t : Cache) (u : BitSearch.Acc) (ans : Answer) :=
  u.status=ans.found.toNat ∧ (ans.found=false → Memo.Preserves r t u.tab)

theorem fold
    (ih : ∀ y m, rel y (child r n m) → ∀ b : BitSearch.Acc, b.status=0 → Memo.SafeAt r d b.tab →
      Answered r b.tab (y.apply (BitSearch.go ⟨cfg,true,0⟩ d) b) (solve r d (child r n m)))
    {xs : List Frame} {ms : List Chess.Move}
    (pairs : Paired (fun y m => rel y (child r n m)) xs ms)
    (zero : a.status=0) (safe : Memo.SafeAt r d a.tab) :
    Answered r a.tab (Correct.visit (BitSearch.go ⟨cfg,true,0⟩ d) xs a)
      (Chess.Cpp.visit (fun m => solve r d (child r n m)) ms) := by
  induction pairs generalizing a with
  | nil => exact ⟨zero,fun _ => Memo.Preserves.refl _ _⟩
  | @cons y m ys ms ok _ recCalls =>
    obtain ⟨e,p⟩ := ih y m ok a zero safe
    rw [Correct.visit,Chess.Cpp.visit]
    cases h : (solve r d (child r n m)).found with
    | true =>
      simp only [h] at e
      rw [if_pos (show (_ != 0) = true by rw [e];rfl),if_pos rfl]
      exact ⟨by rwa [h], fun neg => (Bool.noConfusion (neg.symm.trans h))⟩
    | false =>
      rw [h] at e
      have next := recCalls e (p h d safe)
      rw [if_neg (show ¬(_ != 0) = true by rw [e];decide), if_neg (by decide)]
      exact ⟨next.1,fun f => (p h).trans (next.2 f)⟩

def bytes (r : Chess.Cpp.Config) (rel : Frame → Node → Prop) : Prop :=
  ∀ x n, rel x n → 0 ≤ n.slack → 0 ≤ n.doomed → allowedProbe x →
    ∃ v dead, Memo.Encodes r (frame x) n v dead

theorem safe_follows (rank : n.rank=d)
    (paths : ∀ b : BitSearch.Acc, b.status=0 → (d=0 ∨ Memo.SafeAt r (d-1) b.tab) →
      Answered r b.tab ((gate ⟨cfg,false,0⟩ x b).follow (cont cfg x d)) (solve r d n))
    (rep : allowedProbe x → ∃ v dead, Memo.Encodes r (frame x) n v dead)
    (zero : a.status=0) (safe : Memo.SafeAt r d a.tab) :
    Answered r a.tab (x.apply (BitSearch.go ⟨cfg,true,0⟩ d) a) (solve r d n) := by
  rcases probe cfg x d a zero with eq|⟨eligible,lookup⟩
  · rw [eq]
    apply paths _ zero
    cases d
    · exact .inl rfl
    · exact .inr safe.lower
  · obtain ⟨v,dead,ok⟩ := rep eligible
    split at lookup
    · rename_i hit
      have no := Memo.no_false_hit ok (Nat.le_of_eq rank) safe
        (g:=cfg.g) (count:=a.count+1) hit
      rw [search,rank] at no
      rw [lookup]
      exact ⟨by rw [no];exact zero,fun _ => Memo.Preserves.refl _ _⟩
    · rw [lookup]
      have low : d=0 ∨ Memo.SafeAt r (d-1) (consult cfg x a).tab := by
        cases d
        · exact .inl rfl
        · exact .inr (Memo.safe_below ok rank safe)
      have answer := paths {a with tab:=(consult cfg x a).tab} zero low
      refine ⟨answer.1,fun lost => ?_⟩
      have failed : (search r n).found=false := by rwa [search,rank]
      exact (Memo.discharged ok failed).trans (answer.2 lost)

theorem simulate (data : Direct ⟨cfg,false,0⟩ r rel) (mem : bytes r rel)
    (link : rel x n) (rank : n.rank=d)
    (zero : a.status=0) (safe : Memo.SafeAt r d a.tab) :
    Answered r a.tab (x.apply (BitSearch.go ⟨cfg,true,0⟩ d) a) (solve r d n) := by
  induction d using Nat.strongRecOn generalizing x n a with
  | ind d ih =>
    have st := data.state x n link
    by_cases neg : n.slack < 0
    · have e : inspect r n = .reject := by simp [inspect,neg]
      rw [solve.eq_1,e,Frame.apply,go_negative (by rw [st.slack];exact neg)]
      exact ⟨zero,fun _ => Memo.Preserves.refl _ _⟩
    have live := Int.not_lt.mp neg
    by_cases bad : n.w < dNeed r n ∨ n.doomed < 0
    · have e : inspect r n = .reject := by simp only [inspect,if_neg neg,if_pos bad]
      rw [Physical.early (opt:=⟨cfg,true,0⟩) d st zero (.inl rfl) live bad]
      exact ⟨by simp [encode],fun _ => by simp [encode];exact Memo.Preserves.refl _ _⟩
    apply safe_follows rank _ (mem x n link live (by omega)) zero safe
    intro b z low
    have case0 := data.later x n link live (by omega) (by omega) b z (.inl rfl)
    rw [solve.eq_1]
    unfold Fits at case0
    cases br : inspect r n with
    | reject =>
      rw [br] at case0
      rw [case0];exact ⟨z,fun _ => Memo.Preserves.refl _ _⟩
    | success =>
      rw [br] at case0
      rw [case0];exact ⟨rfl,fun _ => Memo.Preserves.refl _ _⟩
    | branch ex sp t =>
      rw [br] at case0
      obtain ⟨src,dst,h,pairs⟩ := case0
      rw [h]
      cases d with
      | zero => exact ⟨z,fun _ => Memo.Preserves.refl _ _⟩
      | succ d =>
        have prev : Memo.SafeAt r d b.tab := low.resolve_left (Nat.succ_ne_zero _)
        have folded := fold (cfg:=cfg) (a:=bump b) (d:=d) (r:=r) (n:=n)
          (fun y m ok t s good => ih d (Nat.lt_succ_self _) ok
            (Nat.succ.inj ((MemoDFS.branch_rank br m).trans rank)) s good) pairs z prev
        exact ⟨folded.1,folded.2⟩

#print axioms simulate
end BitSearch.Correct.Physical
