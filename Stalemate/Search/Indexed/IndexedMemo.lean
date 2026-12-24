import Stalemate.Search.Indexed.IndexedDFS
import Stalemate.Search.Memo.MemoRun

/-! Indexed version of the limit, restart and direct-mapped cache.
    Each operation has the same observable answer and count as MemoDFS. -/
namespace Chess.Cpp.Indexed
open Ledger Groups MemoDFS

def interrupted (r : Config) : Nat → Node → Nat → Option Answer
  | fuel,cur,q =>
    let n := pack cur
    if n.slack < 0 then some ⟨false,0⟩ else
    if q=0 then none else
      match view r n with
      | .reject => some ⟨false,1⟩
      | .success => some ⟨true,1⟩
      | .branch ex sp t =>
        match fuel with
        | 0 => some ⟨false,1⟩
        | d+1 => (shortVisit (fun m => interrupted r d (child r n m))
              (Fused.children r n ex sp t) (q-1)).map addNode
termination_by fuel => fuel


theorem interrupted_eq (r : Config) (fuel : Nat) (n : Node) (q : Nat) :
    interrupted r fuel n q = MemoDFS.interrupted r fuel n q := by
  induction fuel generalizing n q with
  | zero => rw [interrupted.eq_1, MemoDFS.interrupted.eq_1,pack_eq,view_eq]; cases inspect r n <;> rfl
  | succ d ih =>
    rw [interrupted.eq_1,MemoDFS.interrupted.eq_1,pack_eq,view_eq]
    cases inspect r n <;> simp only [show (fun m => interrupted r d (child r n m)) = (fun m => MemoDFS.interrupted r d (child r n m)) from funext (fun _ => funext (ih _)), Fused.children_eq]

def earlyRun (r : Config) (plies q : Nat) : Option Answer :=
  let go := fun (n : Node) => interrupted r n.rank n
  if plies=18 then go (root r white 9 9 0) q else
    resume q (go (root r black (plies/2) ((plies+1)/2)
      (if plies%2=0 then 1 else 0)) q) (go (root r white (plies/2) (plies/2) 0))


theorem earlyRun_eq (r : Config) (plies q : Nat) :
    earlyRun r plies q=MemoDFS.earlyRun r plies q := by
  have eq := fun a b => funext (interrupted_eq r a b)
  simp only [earlyRun,MemoDFS.earlyRun,eq]

def earlyList (pot : Array Int → Potential) (plies : Nat) :
    List (Array Int) → Nat → Option Answer
  | [],_ => some ⟨false,0⟩
  | x::xs,q => resume q (earlyRun (fromInput x (pot x)) plies q) (earlyList pot plies xs)


theorem earlyList_eq (pot : Array Int → Potential) (plies : Nat)
    (xs : List (Array Int)) (q : Nat) :
    earlyList pot plies xs q=MemoDFS.earlyList pot plies xs q := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    rw [earlyList,MemoDFS.earlyList,earlyRun_eq,funext ih]

variable {K : Type} [DecidableEq K]
def ready (r : Config) (n : Node) (dep : Nat) : Bool :=
  decide (4 ≤ dep) && n.p.turn && decide (0 ≤ n.slack ∧ n.slack ≤ 255 ∧
      0 ≤ n.doomed ∧ n.doomed ≤ 15) &&
  let d := focus r n
  let cap := owed r n
  let sp := spare n d
  let t := masks r n cap sp
  decide (d ≤ n.w ∧ cap ≤ n.a) && !done n cap d && timeLeft n &&
    decide (t.req.length ≤ n.a ∧ t.ngr ≤ n.a ∧ t.nextra ≤ sp+t.free)


theorem ready_eq (r : Config) (n : Node) (dep : Nat) :
    ready r n dep = MemoDFS.ready r n dep := by simp only [ready,MemoDFS.ready,focus_eq]

def work (r : Config) (n : Node) (next : Move → MemoDFS.Table K → Result K)
    (fuel : Nat) (ts : MemoDFS.Table K) : Result K :=
  match view r n with
  | .reject => ⟨⟨false,if n.slack < 0 then 0 else 1⟩,ts⟩
  | .success => ⟨⟨true,1⟩,ts⟩
  | .branch ex sp t =>
    if fuel=0 then ⟨⟨false,1⟩,ts⟩ else
      let b := scan next (Fused.children r n ex sp t) ts
      ⟨addNode b.ans,b.cache⟩


omit [DecidableEq K] in
theorem work_eq (r : Config) (n : Node) (next : Move → MemoDFS.Table K → Result K)
    (fuel : Nat) (ts : MemoDFS.Table K) :
    work r n next fuel ts = MemoDFS.work r n next fuel ts := by
  simp only [work,MemoDFS.work,view_eq,Fused.children_eq]
  cases inspect r n <;> rfl

def dfs (r : Config) (f : Policy K) : Nat → Nat → Node → MemoDFS.Table K → Result K
  | fuel,dep,cur,ts =>
    let n := pack cur
    let z := probe f n (ready r n dep) ts
    if z.1 then ⟨⟨false,1⟩,ts⟩ else
      match fuel with
      | 0 => work r n (fun _ t => ⟨⟨false,0⟩,t⟩) 0 z.2
      | d+1 => work r n (fun m => dfs r f d (dep+1) (child r n m)) (d+1) z.2
termination_by fuel => fuel

def cached (r : Config) (f : Policy K) (n : Node) : Answer :=
  (dfs r f n.rank 0 n (empty f)).ans


theorem dfs_eq (r : Config) (policy : Policy K) (fuel dep : Nat) (n : Node) (ts : MemoDFS.Table K) :
    dfs r policy fuel dep n ts=MemoDFS.dfs r policy fuel dep n ts := by
  induction fuel generalizing dep n ts with
  | zero => rw [dfs.eq_1,MemoDFS.dfs.eq_1,pack_eq,ready_eq]; simp only [work_eq]
  | succ d ih =>
    rw [dfs.eq_2,MemoDFS.dfs.eq_2,pack_eq,ready_eq]
    simp only [work_eq, show (fun m => dfs r policy d (dep+1) (child r n m)) = (fun m => MemoDFS.dfs r policy d (dep+1) (child r n m)) from funext (fun m => funext (ih _ _))]

theorem cached_eq (r : Config) (f : Policy K) (n : Node) :
    cached r f n = MemoDFS.cached r f n := by simp only [cached,MemoDFS.cached,dfs_eq]

def cachedRun (r : Config) (hash : Node → Nat) (bits plies : Nat) : Answer :=
  let go := cached r (policy r hash bits)
  if plies=18 then go (root r white 9 9 0)
  else orElseRun (go (root r black (plies/2) ((plies+1)/2)
      (if plies%2=0 then 1 else 0))) fun _ =>
    go (root r white (plies/2) (plies/2) 0)


theorem cachedRun_eq (r : Config) (hash : Node → Nat) (bits plies : Nat) :
    cachedRun r hash bits plies=MemoDFS.cachedRun r hash bits plies := by
  simp only [cachedRun,MemoDFS.cachedRun,cached_eq]

def cachedList (pot : Array Int → Potential) (hash : Node → Nat) (bits plies : Nat) :
    List (Array Int) → Answer
  | [] => ⟨false,0⟩
  | x::xs => orElseRun (cachedRun (fromInput x (pot x)) hash bits plies)
      (fun _ => cachedList pot hash bits plies xs)


theorem cachedList_eq (pot : Array Int → Potential) (hash : Node → Nat)
    (bits plies : Nat) (xs : List (Array Int)) :
    cachedList pot hash bits plies xs=MemoDFS.cachedList pot hash bits plies xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [cachedList,MemoDFS.cachedList,cachedRun_eq,ih]

def restart (pot : Array Int → Potential) (hash : Node → Nat)
    (bits limit : Nat) (xs : Array Int) (plies : Nat) : Answer :=
  if plies=18 then
    match earlyList pot plies (alternatives xs) limit with
    | some a => a
    | none => cachedList pot hash bits plies (alternatives xs)
  else evaluate pot xs plies


theorem restart_eq (pot : Array Int → Potential) (hash : Node → Nat)
    (bits limit : Nat) (xs : Array Int) (plies : Nat) :
    restart pot hash bits limit xs plies=MemoDFS.restart pot hash bits limit xs plies := by
  simp only [restart,MemoDFS.restart,earlyList_eq,cachedList_eq,evaluate_eq]
  cases MemoDFS.earlyList pot plies (alternatives xs) limit <;> rfl

theorem decision (pot : Array Int → Potential) (hash : Node → Nat)
    (xs : Array Int) (plies : Nat) :
    (restart pot hash 15 1500000 xs plies).found=(Cpp.evaluate pot xs plies).found := by
  rw [restart_eq, MemoDFS.cpp_restart]

#print axioms restart_eq
#print axioms decision
end Chess.Cpp.Indexed
