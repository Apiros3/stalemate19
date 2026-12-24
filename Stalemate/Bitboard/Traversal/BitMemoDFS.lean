import Stalemate.Bitboard.Traversal.BitCached
namespace BitSearch.Correct
open Chess.Cpp
open Chess.Cpp.MemoDFS (Table Result Policy)
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

variable {K : Type} [DecidableEq K] {opt : Run} {r : Chess.Cpp.Config}
    {rel : Frame → Node → Prop} {x : Frame} {n : Node} {a : BitSearch.Acc}
    {policy : Policy K} {table : Cache → Table K → Prop} {ts : Table K}

theorem simulate_memo (data : CachedLocal opt r rel policy table) (f : Nat) (link : rel x n)
    (zero : a.status=0) (start : table a.tab ts) :
    Out table a (x.apply (go opt f) a) (MemoDFS.dfs r policy f x.depth n ts) := by
  induction f using Nat.strongRecOn generalizing x n a ts with
  | ind f ih =>
    have h := data.state x n link
    by_cases neg : n.slack < 0
    · have e : inspect r n = .reject := by simp [inspect,neg]
      have skip : MemoDFS.ready r n x.depth = false := by
        simp [MemoDFS.ready,show ¬0 ≤ n.slack by omega]
      unfold Frame.apply
      rw [go_negative (by rw [h.slack]; exact neg)]
      rw [MemoDFS.dfs.eq_def]
      dsimp only
      rw [skip]
      cases f <;> simp [MemoDFS.probe,MemoDFS.work,e,neg,Out,start,zero]
    have live := Int.not_lt.mp neg
    by_cases bad : n.w < dNeed r n ∨ n.doomed < 0
    · have e : inspect r n = .reject := by
        simp only [inspect,if_neg neg,if_pos bad]
      have skip : MemoDFS.ready r n x.depth = false := by
        rcases bad with bad|bad
        · simp [MemoDFS.ready,show ¬dNeed r n ≤ n.w by omega]
        · simp [MemoDFS.ready,show ¬0 ≤ n.doomed by omega]
      rw [early f data.rates h zero (.inl data.unlimited) live bad]
      rw [MemoDFS.dfs.eq_def]
      dsimp only
      rw [skip,solve.eq_1,e]
      cases f <;> simp [MemoDFS.probe,MemoDFS.work,e,neg,Out,start,encode,data.unlimited]
    have fit := data.later x n link live (by omega) (by omega) a ts zero start
    rw [next_level,MemoDFS.dfs.eq_def]
    dsimp only at fit ⊢
    split at fit
    · rename_i hit
      rw [if_pos hit,fit]
      exact ⟨zero,rfl,start⟩
    · rename_i miss
      rw [if_neg miss]
      obtain ⟨us,mem,fit⟩ := fit
      dsimp only at fit
      cases view : inspect r n with
      | reject =>
        rw [view] at fit
        rw [fit]
        cases f <;> simp [MemoDFS.work,view,neg,Out,start,zero,mem,Gate.follow,bump]
      | success =>
        rw [view] at fit
        rw [fit]
        cases f <;> simp [MemoDFS.work,view,neg,Out,start,zero,mem,Gate.follow,bump]
      | branch ex sp t =>
        rw [view] at fit
        obtain ⟨src,dst,branch,pairs⟩ := fit
        rw [branch]
        cases f with
        | zero => simp [MemoDFS.work,view,Out,zero,mem,Gate.follow,bump]
        | succ d =>
          have recCalls := scan_pair (policy:=policy) (table:=table) (f:=d) (dep:=x.depth+1)
            (fun y m ok b s z l => ih d (Nat.lt_succ_self _) ok z l) pairs
            (fun _ hy => member_depth hy) (a:={bump a with tab:=us}) zero mem
          simp only [MemoDFS.work,view,Nat.succ_ne_zero,if_false,Gate.follow]
          refine ⟨recCalls.1,?_,recCalls.2.2⟩
          rw [recCalls.2.1]
          simp [bump,addNode,Nat.add_assoc,Nat.add_comm 1]

#print axioms simulate_memo
end BitSearch.Correct
