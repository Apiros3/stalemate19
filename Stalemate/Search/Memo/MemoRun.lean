import Stalemate.Search.Memo.MemoLimit

/-! The interrupted 18-ply pass and the unlimited memoized restart, including
    the second turn arrangement and optional alternate promotion. Each new root
    sees an empty cache (the observable effect of changing generations). -/
namespace Chess.Cpp.MemoDFS

def cachedRun (r : Config) (hash : Node → Nat) (bits plies : Nat) : Answer :=
  let go := cached r (policy r hash bits)
  if plies=18 then go (root r white 9 9 0)
  else orElseRun (go (root r black (plies/2) ((plies+1)/2)
      (if plies%2=0 then 1 else 0))) fun _ =>
    go (root r white (plies/2) (plies/2) 0)

theorem or_found (x : Answer) (y : Unit → Answer) :
    (orElseRun x y).found = (x.found || (y ()).found) := by
  cases h : x.found <;> simp [orElseRun,h]

theorem cachedRun_correct (r : Config) (hash : Node → Nat) (bits plies : Nat) :
    (cachedRun r hash bits plies).found=(run r plies).found := by
  unfold cachedRun run
  dsimp only
  split <;> simp only [or_found,cached_root]

def cachedList (pot : Array Int → Potential) (hash : Node → Nat) (bits plies : Nat) :
    List (Array Int) → Answer
  | [] => ⟨false,0⟩
  | x::xs => orElseRun (cachedRun (fromInput x (pot x)) hash bits plies)
      (fun _ => cachedList pot hash bits plies xs)

theorem cachedList_correct (pot : Array Int → Potential) (hash : Node → Nat)
    (bits plies : Nat) (xs : List (Array Int)) :
    (cachedList pot hash bits plies xs).found=(evaluate.loop pot plies xs).found := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cachedList,evaluate.loop,or_found,or_found,cachedRun_correct,ih]

def restart (pot : Array Int → Potential) (hash : Node → Nat)
    (bits limit : Nat) (xs : Array Int) (plies : Nat) : Answer :=
  if plies=18 then
    match earlyList pot plies (alternatives xs) limit with
    | some a => a
    | none => cachedList pot hash bits plies (alternatives xs)
  else evaluate pot xs plies

theorem restart_correct (pot : Array Int → Potential) (hash : Node → Nat)
    (bits limit : Nat) (xs : Array Int) (plies : Nat) :
    (restart pot hash bits limit xs plies).found=(evaluate pot xs plies).found := by
  unfold restart
  split
  · rw [earlyList_cut,cut]
    by_cases h : (evaluate.loop pot plies (alternatives xs)).nodes ≤ limit
    · rw [if_pos h]; rfl
    · rw [if_neg h]; exact cachedList_correct pot hash bits plies (alternatives xs)
  · rfl

theorem cpp_restart (pot : Array Int → Potential) (hash : Node → Nat)
    (xs : Array Int) (plies : Nat) :
    (restart pot hash 15 1500000 xs plies).found = (evaluate pot xs plies).found :=
  restart_correct pot hash 15 1500000 xs plies

#print axioms cpp_restart
end Chess.Cpp.MemoDFS
