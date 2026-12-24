import Stalemate.Bitboard.Traversal.BitMemoDFS
import Stalemate.Search.Indexed.IndexedMemo

/-! Actual 17-ply and 18-ply calls. Per-alternative results include the
    1,500,000-node interruption and node counts carried across retries. -/
namespace BitSearch.Correct
open Chess.Cpp
set_option maxHeartbeats 125000

def initial (r : Config) (c : Chess.Side) (w a : Nat) : Frame :=
  ⟨init,if c then 0 else 1,w,a,0,r.cm != 0,r.extra,
     (a:Int)+2*(2*((a:Int)-pop r.missing)+r.extra)-r.base⟩

def initialAcc (opt : Run) (prior : Nat) : BitSearch.Acc :=
  ⟨0,prior,if opt.cache then Array.replicate 32768 none else #[]⟩

def Begin (cfg : Config) (r : Chess.Cpp.Config) (rel : Frame → Node → Prop)
    (c : Chess.Side) (w a : Nat) :=
  rel (initial cfg c w a) (Chess.Cpp.root r c w a 0)

variable {cfg : Config} {r : Chess.Cpp.Config} {rel : Frame → Node → Prop}

theorem root_eq {l : Nat} (law : Local ⟨cfg,false,l⟩ r rel)
    {c : Chess.Side} {w a : Nat} (beg : Begin cfg r rel c w a)
    {prior : Nat} (lim : l=0 ∨ prior ≤ l) :
    BitSearch.root ⟨cfg,false,l⟩ (if c then 0 else 1) w a prior =
      encode l ⟨0,prior,#[]⟩ (search r (Chess.Cpp.root r c w a 0)) :=
  simulate (a:=⟨0,prior,#[]⟩) law (w+a) beg rfl lim

def pair (a : Answer) := (a.found.toNat,a.nodes)
theorem root_cached {hash : Node → Nat}
    {table : Cache → MemoDFS.Table MemoDFS.Key → Prop}
    (law : CachedLocal ⟨cfg,true,0⟩ r rel (MemoDFS.policy r hash 15) table)
    {c : Chess.Side} {w a : Nat} (beg : Begin cfg r rel c w a)
    (empty : table (Array.replicate 32768 none) (MemoDFS.empty (MemoDFS.policy r hash 15)))
    (prior : Nat) :
    let out := BitSearch.root ⟨cfg,true,0⟩ (if c then 0 else 1) w a prior
    let ans := MemoDFS.cached r (MemoDFS.policy r hash 15) (Chess.Cpp.root r c w a 0)
    (out.status,out.count-prior) = pair ans := by
  have proof := simulate_memo law (w+a) beg (a:=⟨0,prior,Array.replicate 32768 none⟩) rfl empty
  refine Prod.ext proof.1 ?_
  exact (congrArg (fun a => a-prior) proof.2.1).trans (Nat.add_sub_cancel_left _ _)

attribute [local irreducible] BitSearch.root search Chess.Cpp.root

theorem odd (law : Local ⟨cfg,false,0⟩ r rel)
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
      encode 0 ⟨0,prior,#[]⟩ (search r b) := root_eq (prior:=prior) law first (.inl rfl)
  have right (q : Nat) : BitSearch.root opt 0 8 8 q =
      encode 0 ⟨0,q,#[]⟩ (search r w) := root_eq (prior:=q) law second (.inl rfl)
  simp only [left,right,encode,ne_eq,not_true_eq_false,false_and,if_false,pair,orElseRun]
  cases status : (search r b).found <;> simp [status,Nat.add_assoc,Nat.add_sub_cancel_left]

def decode (result : Nat × Nat) : Option Answer :=
  if result.1 = 2 then none else some ⟨result.1==1,result.2⟩

theorem even_first (law : Local ⟨cfg,false,1500000⟩ r rel)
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
    root_eq (prior:=prior) law beg (.inr bound)
  simp only [start,encode,show 1500000 ≠ 0 by decide,true_and]
  by_cases hx : 1500000 < prior + (search r n).nodes
  · rw [if_pos hx]; simp [hx]
  · simp [hx,pair,Nat.add_sub_cancel_left]

theorem even_cut (law : Local ⟨cfg,false,1500000⟩ r rel)
    (beg : Begin cfg r rel Chess.white 9 9) {prior : Nat} (bound : prior ≤ 1500000) :
    decode (BitSearch.run cfg 18 false prior) =
      MemoDFS.earlyRun r 18 (1500000-prior) := by
  rw [even_first law beg bound,MemoDFS.earlyRun_cut,Indexed.run_eq]
  generalize Chess.Cpp.run r 18 = result
  cases result with
  | mk found count =>
    by_cases x : 1500000 < prior + count
    · have nx : ¬count ≤ 1500000-prior := by omega
      simp [x,nx,MemoDFS.cut,decode]
    · have nx : count ≤ 1500000-prior := by omega
      cases found <;> simp [x,nx,MemoDFS.cut,decode,pair]

theorem even_cached {hash : Node → Nat}
    {table : Cache → MemoDFS.Table MemoDFS.Key → Prop}
    (law : CachedLocal ⟨cfg,true,0⟩ r rel (MemoDFS.policy r hash 15) table)
    (beg : Begin cfg r rel Chess.white 9 9)
    (empty : table (Array.replicate 32768 none) (MemoDFS.empty (MemoDFS.policy r hash 15)))
    (prior : Nat) :
    BitSearch.run cfg 18 true prior = pair (Indexed.cachedRun r hash 15 18) := by
  rw [Indexed.cachedRun_eq]
  simp only [BitSearch.run,MemoDFS.cachedRun,show (18==18)=true by rfl,show (18!=18)=false by decide,Bool.not_true,Bool.true_and,Bool.false_and,if_true,Bool.false_eq_true,if_false]
  exact root_cached law beg empty prior

#print axioms odd
#print axioms even_cut
#print axioms even_cached
end BitSearch.Correct
