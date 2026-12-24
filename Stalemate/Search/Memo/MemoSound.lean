import Stalemate.Search.Memo.MemoDFS

/-! Induction on sum of remaining turns. The count of nodes may change.
    The Boolean answer cannot. -/
namespace Chess.Cpp.MemoDFS
open Ledger Groups
variable {K : Type} {f : Policy K} {r : Config} {n : Node} {P : Node → Prop}
    {ts us vs : Table K} {d : Nat}

def Correct (r : Config) (P : Node → Prop) (f : Policy K)
    (ts : Table K) (a : Result K) (expected : Bool) :=
  a.ans.found=expected ∧ (expected=false → Progress r P f ts a.cache)

theorem scan_correct (next : Move → Table K → Result K) (ans : Move → Answer)
    (xs : List Move) (safe : Safe r P f d ts)
    (each : ∀ m ∈ xs, ∀ us, Safe r P f d us → Correct r P f us (next m us) (ans m).found) :
    Correct r P f ts (scan next xs ts) (visit ans xs).found := by
  induction xs generalizing ts with
  | nil => exact ⟨rfl,fun _ => .refl⟩
  | cons m ms ih =>
    have ⟨e,p⟩ := each m List.mem_cons_self ts safe
    rw [scan,visit]
    dsimp only
    rw [e]
    cases h : (ans m).found with
    | true => exact ⟨e,p⟩
    | false =>
      have pre := p h
      have ⟨ok,more⟩ := ih (safe.progress pre)
        (fun x hx => each x (List.mem_cons_of_mem m hx))
      exact ⟨ok,fun fail => pre.trans (more fail)⟩

theorem work_zero (u : Move → Table K → Result K) :
    Correct r P f ts (work r n u 0 ts) (solve r 0 n).found := by
  rw [solve.eq_1,work]
  cases inspect r n <;> exact ⟨rfl,fun _ => .refl⟩

theorem work_succ (u : Move → Table K → Result K) (safe : Safe r P f d ts)
    (each : ∀ ex sp t, inspect r n=.branch ex sp t → ∀ m ∈ children r n ex sp t,
      ∀ us, Safe r P f d us → Correct r P f us (u m us) (solve r d (child r n m)).found) :
    Correct r P f ts (work r n u (d+1) ts) (solve r (d+1) n).found := by
  rw [solve.eq_1,work]
  cases v : inspect r n with
  | reject | success => exact ⟨rfl,fun _ => .refl⟩
  | branch ex sp t =>
    have ok := scan_correct u (fun m => solve r d (child r n m))
      (children r n ex sp t) safe (each ex sp t v)
    exact ⟨ok.1,ok.2⟩

variable [DecidableEq K]
theorem after_probe {b : Bool} {a : Result K} (law : Law r P f) (hn : P n)
    (rank : n.rank=d)
    (ok : Correct r P f (probe f n b ts).2 a (solve r d n).found) :
    Correct r P f ts a (solve r d n).found := by
  refine ⟨ok.1,fun fail => ?_⟩
  have lost : (search r n).found=false := by rwa [search,rank]
  exact (discharged law hn lost b).trans (ok.2 fail)

theorem dfs_correct (law : Law r P f) (valid : P n) (rank : n.rank=d)
    (safe : Safe r P f d ts) (dep : Nat) :
    Correct r P f ts (dfs r f d dep n ts) (solve r d n).found := by
  induction d generalizing dep ts n with
  | zero =>
    rw [dfs.eq_1]
    split
    · rename_i h
      have fail := safe n valid (Nat.le_of_eq rank) (hit h)
      rw [search,rank] at fail
      exact ⟨fail.symm,fun _ => .refl⟩
    · apply after_probe law valid rank
      exact work_zero _
  | succ d ih =>
    rw [dfs.eq_2]
    split
    · rename_i h
      have fail := safe n valid (Nat.le_of_eq rank) (hit h)
      rw [search,rank] at fail
      exact ⟨fail.symm,fun _ => .refl⟩
    · apply after_probe law valid rank
      apply work_succ _ (safe_below law valid rank safe _)
      intro ex sp t br m mem us ok
      have eq := branch_rank br m
      exact ih (law.descend n valid m (child_allowed mem)) (by omega) ok _

theorem cached_correct (law : Law r P f) (valid : P n) :
    (cached r f n).found = (search r n).found :=
  (dfs_correct law valid rfl empty_safe 0).1

#print axioms dfs_correct
#print axioms cached_correct
end Chess.Cpp.MemoDFS
