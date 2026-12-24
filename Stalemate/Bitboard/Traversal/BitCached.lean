import Stalemate.Bitboard.Traversal.BitSimulation
import Stalemate.Search.Memo.MemoRun
namespace BitSearch.Correct
open Chess.Cpp
open Chess.Cpp.MemoDFS (Table Result Policy)
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

variable {K : Type} [DecidableEq K] {opt : Run} {r : Chess.Cpp.Config}
    {rel : Frame → Node → Prop} {x : Frame} {n : Node} {a : BitSearch.Acc}
    {policy : Policy K} {table : Cache → Table K → Prop} {ts : Table K}

/-- Accept any proven correspondence of slot arrays, including different
    physical key encodings. -/
def Out (table : Cache → Table K → Prop) (a b : BitSearch.Acc) (z : Result K) : Prop :=
  b.status = z.ans.found.toNat ∧ b.count = a.count + z.ans.nodes ∧ table b.tab z.cache

def SameScan (opt : Run) (r : Chess.Cpp.Config) (rel : Frame → Node → Prop)
    (table : Cache → Table K → Prop) (x : Frame) (n : Node)
    (a : BitSearch.Acc) (ts : Table K) : Prop :=
  ∃ us, table us ts ∧
    let out := {bump a with tab:=us}
    match inspect r n with
    | .reject => gate opt x a = Gate.stop out
    | .success => gate opt x a = Gate.stop {out with status:=1}
    | .branch ex sp t =>
      ∃ src dst, gate opt x a = Gate.branch ex sp src dst out ∧
        Paired (fun y m => rel y (child r n m)) (children opt x ex sp src dst)
          (Chess.Cpp.children r n ex sp t)

structure CachedLocal (opt : Run) (r : Chess.Cpp.Config) (rel : Frame → Node → Prop)
    (policy : Policy K) (table : Cache → Table K → Prop) : Prop where
  unlimited : opt.cutoff=0
  rates : Rates opt.r r.tg
  state : ∀ x n, rel x n → State opt x n
  later : ∀ x n, rel x n → 0 ≤ n.slack → dNeed r n ≤ n.w → 0 ≤ n.doomed →
    ∀ (a : BitSearch.Acc) ts, a.status=0 → table a.tab ts →
    let z := MemoDFS.probe policy n (MemoDFS.ready r n x.depth) ts
    if z.1 then gate opt x a = Gate.stop (bump a)
    else SameScan opt r rel table x n a z.2

def Deeper (dep : Nat) (rel : Frame → Node → Prop) (x : Frame) (n : Node) :=
  rel x n ∧ x.depth=dep

/-- The caller records the depth of its parent. Every accepted move in
    the real bitboard generator increments that depth. -/
theorem attempt_depth (opt : Run) (x : Frame) (e s : Nat) (m : Move) :
    ∀ y, attempt opt x e s m = some y → y.depth = x.depth+1 := by
  let test : Option Frame → Bool := fun z => z.all (fun y => decide (y.depth = x.depth+1))
  have holds : test (attempt opt x e s m) = true := by
    rw [attempt,choose_natural opt x e s m none some test]
    cases x
    simp only [choose,Id.run,Id.bind_eq, Id.pure_eq,test,Option.all_none,Option.all_some,
      decide_true,eq_self,ite_self]
  intro y h
  simpa [test,h] using holds

theorem member_depth {e s : Nat} {src dst : U} {y : Frame}
    (hy : y ∈ children opt x e s src dst) : y.depth = x.depth+1 := by
  obtain ⟨m,_,ok⟩ := List.mem_filterMap.mp hy
  exact attempt_depth opt x e s m y ok

theorem scan_pair {f dep : Nat}
    (recCalls : ∀ y n, rel y n → ∀ (a : BitSearch.Acc) ts, a.status=0 → table a.tab ts →
      Out table a (y.apply (go opt f) a) (MemoDFS.dfs r policy f y.depth n ts))
    {xs : List Frame} {ms : List Chess.Move}
    (align : Paired (fun y m => rel y (child r n m)) xs ms)
    (depth : ∀ y ∈ xs, y.depth=dep)
    (zero : a.status=0) (start : table a.tab ts) :
    Out table a (visit (go opt f) xs a)
      (MemoDFS.scan (fun m => MemoDFS.dfs r policy f dep (child r n m)) ms ts) := by
  induction align generalizing a ts with
  | nil => exact ⟨zero,rfl,start⟩
  | @cons y m ys ms ok _ ih =>
    have h := recCalls y _ ok a ts zero start
    rw [depth y (by simp)] at h
    rw [visit,MemoDFS.scan]
    dsimp only
    generalize h1 : y.apply (go opt f) a = u at h ⊢
    generalize h2 : MemoDFS.dfs r policy f dep (child r n m) ts = v at h ⊢
    obtain ⟨status,count,mem⟩ := h
    cases hv : v.ans.found with
    | false =>
      rw [hv] at status
      change u.status = 0 at status
      have tail := ih (fun z hz => depth z (by simp [hz])) status mem
      simp only [status,bne_self_eq_false,Bool.false_eq_true,if_false]
      exact ⟨tail.1,by dsimp;rw [tail.2.1,count,Nat.add_assoc],tail.2.2⟩
    | true =>
      rw [hv] at status
      have stop : (u.status != 0) = true := by rw [status];decide
      simp only [stop,if_true]
      exact ⟨by rw [hv];exact status,count,mem⟩
#print axioms member_depth
#print axioms scan_pair
end BitSearch.Correct
