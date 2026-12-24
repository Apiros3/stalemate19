import Stalemate.Search.Reference.SearchCapture

/-! Move enumeration, depth induction and early termination for Solver::solve. -/
namespace Chess.Cpp
open Ledger Kind Groups

variable {r : Config} {n : Node} {p : Pos} {k : Kind} {m : Move}

theorem offered (ok : allowed p k m=true) : m ∈ offers p := by
  rcases m with ⟨s,t,z⟩
  simp only [allowed,Bool.and_eq_true,inside,decide_eq_true_eq] at ok
  have hs := (mem_bits s).mpr ((mem_squares s).mpr ok.1.1.1.1.1.1)
  have ht := (mem_bits t).mpr ((mem_squares t).mpr ok.1.1.1.1.1.2)
  have src : p.board s = some (p.turn,k) := ok.1.1.1.1.2
  have mine : owns p p.turn s = true := by simp [owns,src]
  refine List.mem_flatMap.mpr ⟨s,hs,?_⟩
  rw [if_pos mine]
  refine List.mem_flatMap.mpr ⟨t,ht,?_⟩
  have eq : asKind p s = k := by simp [asKind,src]
  simp only [eq]
  refine List.mem_map.mpr ⟨z,?_,rfl⟩
  have h := ok.1.1.2
  change (if promotes p.turn k t then decide (z ≠ pawn ∧ z ≠ king) else decide (z = queen)) = true at h
  split at h <;> rename_i g <;> simp [g] <;> cases z <;> simp_all

theorem child_mem {ex sp : Nat} {t : Tests}
    (ok : allowed n.p k m=true)
    (src : sourceOK r.tg n.p n.l n.pending ex k m=true)
    (dst : t.dst n.p n.a sp m.dst=true)
    (rule : stepOK r.tg n.p n.l n.pending ex sp k m=true)
    (credit : 0 ≤ (advance r n k m).slack) : m ∈ children r n ex sp t := by
  have h := ok
  simp only [allowed,Bool.and_eq_true] at h
  have test : admissible r n ex sp t m=true := by
    simp only [admissible,mover ok,src,dst,h.1.1.1.2,h.1.2,rule,ok,
      decide_eq_true (show 0 ≤ n.slack + change r n k m from credit),Bool.and_self]
  unfold children
  simp only [List.mem_append,List.mem_filter]
  cases a : isCastle (asKind n.p m.src) m <;> simp [offered ok,test]

theorem visit_found {f : Move → Answer} {xs : List Move} :
    (visit f xs).found = true ↔ ∃ m ∈ xs, (f m).found = true := by
  induction xs with
  | nil => simp [visit]
  | cons x xs ih =>
    cases h : (f x).found <;> simp [visit,h,ih]

theorem branch_found {d ex sp : Nat} {t : Tests}
    (br : inspect r n = .branch ex sp t) :
    (solve r (d+1) n).found=true ↔
      ∃ m ∈ children r n ex sp t, (solve r d (child r n m)).found=true := by
  rw [solve.eq_1,br]
  exact visit_found

theorem solve_last {fuel : Nat} (good : 0 ≤ n.slack) (room : 0 ≤ n.doomed)
    (need0 : dNeed r n = 0) (cap : owed r n = 0)
    (turn : n.p.turn=white) (st : stale n.p=true) : (solve r fuel n).found=true := by
  have doneNow : inspect r n = .success := by
    simp [inspect,done,need0,cap,turn,white,st,show ¬ n.slack < 0 by omega,show ¬ n.doomed < 0 by omega]
  rw [solve.eq_1,doneNow]

theorem solve_step {fuel : Nat} (ok : allowed n.p k m=true)
    (good : 0 ≤ n.slack) (room : 0 ≤ n.doomed)
    (dist : dNeed r n ≤ n.w) (cap : owed r n ≤ n.a) (time : timeLeft n=true)
    (groups : let sp := spare n (dNeed r n)
              (masks r n (owed r n) sp).pass n.a (owed r n) sp = true)
    (dst : let sp := spare n (dNeed r n)
           (masks r n (owed r n) sp).dst n.p n.a sp m.dst = true)
    (src : sourceOK r.tg n.p n.l n.pending (n.w-dNeed r n) k m=true)
    (rule : stepOK r.tg n.p n.l n.pending (n.w-dNeed r n) (spare n (dNeed r n)) k m=true)
    (credit : 0 ≤ (advance r n k m).slack)
    (rest : (solve r fuel (advance r n k m)).found=true) :
    (solve r (fuel+1) n).found=true := by
  cases stop : done n (owed r n) (dNeed r n) with
  | true =>
    have now : inspect r n=.success := by
      simp [inspect,stop,show ¬ n.slack < 0 by omega,show ¬ n.doomed < 0 by omega,
        Nat.not_lt_of_ge dist,Nat.not_lt_of_ge cap]
    rw [solve.eq_1,now]
  | false =>
    have br : inspect r n = .branch (n.w-dNeed r n) (spare n (dNeed r n))
        (masks r n (owed r n) (spare n (dNeed r n))) := by
      dsimp only at groups
      simp [inspect,stop,show ¬ n.slack < 0 by omega,show ¬ n.doomed < 0 by omega,
        Nat.not_lt_of_ge dist,Nat.not_lt_of_ge cap,time,groups]
    refine (branch_found br).mpr ⟨m,child_mem ok src dst rule credit,?_⟩
    rwa [child,mover ok]

theorem inspect_success (success : inspect r n=.success) : n.p.turn=white ∧ stale n.p=true := by
  unfold inspect at success
  split at success <;> try contradiction
  dsimp only at success
  split at success <;> try contradiction
  split at success <;> try contradiction
  split at success
  · rename_i h
    simp only [done,Bool.and_eq_true] at h
    exact ⟨h.1.1.1,h.2⟩
  · split at success
    · split at success <;> contradiction
    · contradiction

/-- No pruning rule can manufacture a successful game. In particular, even
    arbitrary bad potential data cannot make this theorem false. -/
theorem found_game {fuel : Nat} (yes : (solve r fuel n).found=true) :
    ∃ ms q out, ms.length ≤ fuel ∧ Trace 5 n.p n.l ms q out ∧
      q.turn=white ∧ stale q=true := by
  induction fuel generalizing n with
  | zero =>
    rw [solve.eq_1] at yes
    cases v : inspect r n <;> rw [v] at yes <;> try contradiction
    exact ⟨[],n.p,n.l,Nat.le_refl _,.nil,inspect_success v⟩
  | succ fuel ih =>
    cases v : inspect r n with
    | reject => rw [solve.eq_1,v] at yes; contradiction
    | success => exact ⟨[],n.p,n.l,Nat.zero_le _,.nil,inspect_success v⟩
    | branch ex sp t =>
      obtain ⟨m,mem,recYes⟩ := (branch_found v).mp yes
      have h : admissible r n ex sp t m=true := by
        simp only [children,List.mem_append,List.mem_filter] at mem
        rcases mem with a|a <;> exact a.1.2
      have ok : allowed n.p (asKind n.p m.src) m=true := ((Bool.and_eq_true ..).mp h).2
      obtain ⟨ms,q,out,le,tr,turn,st⟩ := ih recYes
      exact ⟨m::ms,q,out,Nat.succ_le_succ le,.cons ok tr,turn,st⟩

end Chess.Cpp
