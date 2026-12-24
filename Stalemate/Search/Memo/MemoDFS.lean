import Stalemate.Search.Reference.SearchDepth

/-! Direct-mapped, replacement-on-miss caching for the C++ search model.
    The index may collide arbitrarily. A hit compares the whole key. A
    call marks *before* exploring its children, hence an entry on the
    active stack need not denote failure until that call returns. -/
namespace Chess.Cpp.MemoDFS
open Ledger Groups
variable {K : Type} [DecidableEq K]
abbrev Table (K : Type) := Array (Option K)

structure Policy (K : Type) where
  key : Node → K
  hash : Node → Nat
  bits : Nat := 15

def slot (f : Policy K) (n : Node) := f.hash n % (2^f.bits)

def empty (f : Policy K) : Table K := Array.replicate (2^f.bits) none

/-- The C++ cache lookup comes after the group counts, and before
    needsmove. Negative slack/doomed fail earlier in the solver. -/
def ready (r : Config) (n : Node) (dep : Nat) : Bool :=
  decide (4 ≤ dep) && n.p.turn && decide (0 ≤ n.slack ∧ n.slack ≤ 255 ∧
      0 ≤ n.doomed ∧ n.doomed ≤ 15) &&
  let d := dNeed r n
  let cap := owed r n
  let sp := spare n d
  let t := masks r n cap sp
  decide (d ≤ n.w ∧ cap ≤ n.a) && !done n cap d && timeLeft n &&
    decide (t.req.length ≤ n.a ∧ t.ngr ≤ n.a ∧ t.nextra ≤ sp+t.free)

def probe (f : Policy K) (n : Node) (enabled : Bool) (ts : Table K) : Bool × Table K :=
  if enabled then
    let i := slot f n
    let k := f.key n
    if ts[i]? = some (some k) then (true,ts)
    else (false,ts.setIfInBounds i (some k))
  else (false,ts)

structure Result (K : Type) where
  ans : Answer
  cache : Table K

def scan (next : Move → Table K → Result K) : List Move → Table K → Result K
  | [],ts => ⟨⟨false,0⟩,ts⟩
  | m::ms,ts =>
    let a := next m ts
    if a.ans.found then a else
      let b := scan next ms a.cache
      ⟨⟨b.ans.found,a.ans.nodes+b.ans.nodes⟩,b.cache⟩

def work (r : Config) (n : Node) (next : Move → Table K → Result K)
    (fuel : Nat) (ts : Table K) : Result K :=
  match inspect r n with
  | .reject => ⟨⟨false,if n.slack < 0 then 0 else 1⟩,ts⟩
  | .success => ⟨⟨true,1⟩,ts⟩
  | .branch ex sp t =>
    if fuel=0 then ⟨⟨false,1⟩,ts⟩ else
      let b := scan next (children r n ex sp t) ts
      ⟨addNode b.ans,b.cache⟩

def dfs (r : Config) (f : Policy K) : Nat → Nat → Node → Table K → Result K
  | fuel,dep,n,ts =>
    let z := probe f n (ready r n dep) ts
    if z.1 then ⟨⟨false,1⟩,ts⟩ else
      match fuel with
      | 0 => work r n (fun _ t => ⟨⟨false,0⟩,t⟩) 0 z.2
      | d+1 => work r n (fun m => dfs r f d (dep+1) (child r n m)) (d+1) z.2
termination_by fuel => fuel

def cached (r : Config) (f : Policy K) (n : Node) : Answer :=
  (dfs r f n.rank 0 n (empty f)).ans

variable {f : Policy K} {r : Config} {n : Node} {P : Node → Prop}
    {ts us vs : Table K} {d : Nat}

def Marked (f : Policy K) (n : Node) (ts : Table K) :=
  ∃ i : Nat, ts[i]? = some (some (f.key n))

/-- Equal keys may forget data irrelevant to future search. -/
structure Law (r : Config) (P : Node → Prop) (f : Policy K) : Prop where
  descend : ∀ n, P n → ∀ m, allowed n.p (asKind n.p m.src) m=true → P (child r n m)
  equal : ∀ n u, P n → P u → f.key n = f.key u →
    n.rank = u.rank ∧ (search r n).found = (search r u).found

omit [DecidableEq K] in
theorem law_of_injective
    (step : ∀ n, P n → ∀ m, allowed n.p (asKind n.p m.src) m=true → P (child r n m))
    (inj : ∀ n u, P n → P u → f.key n = f.key u → n=u) : Law r P f := by
  refine ⟨step,?_⟩
  intro n u hn hu eq
  cases inj n u hn hu eq
  exact ⟨rfl,rfl⟩

/-- At depth d only entries whose rank is at most d are required to be
    exhausted. All ancestors have larger rank. -/
def Safe (r : Config) (P : Node → Prop) (f : Policy K) (d : Nat) (ts : Table K) :=
  ∀ n, P n → n.rank ≤ d → Marked f n ts → (search r n).found=false

/-- After a failed subtree every entry that was not there before is
    exhausted. Any previous entry may have been evicted. -/
def Progress (r : Config) (P : Node → Prop) (f : Policy K) (ts us : Table K) :=
  ∀ n, P n → Marked f n us → Marked f n ts ∨ (search r n).found=false

omit [DecidableEq K] in
theorem Progress.refl : Progress r P f ts ts := fun _ _ h => .inl h

omit [DecidableEq K] in
theorem Progress.trans (a : Progress r P f ts us) (b : Progress r P f us vs) :
    Progress r P f ts vs := by
  intro n hn h
  exact (b n hn h).elim (a n hn) Or.inr

omit [DecidableEq K] in
theorem Safe.progress (safe : Safe r P f d ts) (prog : Progress r P f ts us) :
    Safe r P f d us := by
  intro n hn bound h
  exact (prog n hn h).elim (safe n hn bound) id

omit [DecidableEq K] in
theorem empty_safe : Safe r P f d (empty f) := by
  rintro n _ _ ⟨i,h⟩
  rw [empty,Array.getElem?_replicate] at h
  split at h <;> simp_all

theorem hit {b : Bool} (h : (probe f n b ts).1=true) : Marked f n ts := by
  unfold probe at h
  split at h
  · dsimp only at h
    split at h
    · exact ⟨slot f n,by assumption⟩
    · contradiction
  · contradiction

theorem updated {b : Bool} {u : Node} (h : Marked f u (probe f n b ts).2) :
    Marked f u ts ∨ f.key n = f.key u := by
  obtain ⟨i,h⟩ := h
  unfold probe at h
  split at h
  · dsimp only at h
    split at h
    · exact .inl ⟨_,h⟩
    · dsimp only at h
      rw [Array.getElem?_setIfInBounds] at h
      split at h
      · split at h
        · exact .inr (Option.some.inj (Option.some.inj h))
        · contradiction
      · exact .inl ⟨_,h⟩
  · exact .inl ⟨_,h⟩

theorem safe_below (law : Law r P f) (hn : P n) (rank : n.rank=d+1)
    (safe : Safe r P f (d+1) ts) (b : Bool) :
    Safe r P f d (probe f n b ts).2 := by
  intro u hu low marked
  rcases updated marked with old|fresh
  · exact safe u hu (by omega) old
  · have eq := (law.equal n u hn hu fresh).1
    omega

theorem discharged (law : Law r P f) (hn : P n) (fail : (search r n).found=false)
    (b : Bool) : Progress r P f ts (probe f n b ts).2 := by
  intro u hu marked
  rcases updated marked with old|fresh
  · exact .inl old
  · exact .inr ((law.equal n u hn hu fresh).2.symm.trans fail)

theorem branch_rank {ex sp : Nat} {t : Tests} (br : inspect r n = .branch ex sp t)
    (m : Move) : (child r n m).rank + 1 = n.rank := by
  have tim : timeLeft n=true := by
    unfold inspect at br
    split at br <;> try contradiction
    dsimp only at br
    split at br <;> try contradiction
    split at br <;> try contradiction
    split at br <;> try contradiction
    split at br <;> first | assumption | contradiction
  cases side : n.p.turn <;> simp [timeLeft,child,advance,Node.rank,side] at tim ⊢ <;> omega

theorem child_allowed {ex sp : Nat} {t : Tests} {m : Move} (mem : m ∈ children r n ex sp t) :
    allowed n.p (asKind n.p m.src) m=true := by
  simp only [children,List.mem_append,List.mem_filter] at mem
  rcases mem with a|a <;> exact ((Bool.and_eq_true ..).mp a.1.2).2

end Chess.Cpp.MemoDFS
