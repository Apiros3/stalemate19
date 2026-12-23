import CoverSolve
namespace Chess.Generator.Cpp.Cover
open Ledger Endpoint Kind Reconstruct
noncomputable section
open scoped Classical

def Dominates (a b : Op) := a.delta ≤ b.delta ∧ ∀ t, b.hits t → a.hits t

theorem Dominates.refl (a : Op) : Dominates a a := ⟨Int.le_refl _,fun _ h => h⟩
theorem Dominates.trans {a b c : Op} (x : Dominates a b) (y : Dominates b c) : Dominates a c :=
  ⟨Int.le_trans x.1 y.1,fun t h => x.2 t (y.2 t h)⟩

def insert (x : Op) : List Op → List Op
  | [] => [x]
  | y::ys =>
    if Dominates y x then y::ys
    else if Dominates x y then insert x ys
    else y::insert x ys

def prune : List Op → List Op
  | [] => []
  | x::xs => insert x (prune xs)

theorem insertDominates (x : Op) {op : Op} {xs : List Op} (mem : op ∈ x::xs) :
    ∃ a ∈ insert x xs, Dominates a op := by
  induction xs generalizing op with
  | nil =>
    rw [List.mem_singleton.mp mem]
    exact ⟨x,List.mem_cons_self,.refl _⟩
  | cons y ys ih =>
    rw [insert]
    split
    · next d =>
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨_,List.mem_cons_self,d⟩
      · exact ⟨_,m,.refl _⟩
    split
    · next d =>
      rcases List.mem_cons.mp mem with a|tail
      · exact ih (by simp [a])
      rcases List.mem_cons.mp tail with e|inTail
      · obtain ⟨z,hz,dom⟩ := ih (op:=x) List.mem_cons_self
        subst op; exact ⟨z,hz,dom.trans d⟩
      · exact ih (List.mem_cons_of_mem _ inTail)
    · by_cases same : op=y
      · subst op; exact ⟨_,List.mem_cons_self,.refl _⟩
      have inside : op ∈ x::ys := by simpa [same] using mem
      obtain ⟨z,hz,dom⟩ := ih inside
      exact ⟨_,List.mem_cons_of_mem _ hz,dom⟩

theorem pruneDominates {op : Op} {xs : List Op} (mem : op ∈ xs) :
    ∃ a ∈ prune xs, Dominates a op := by
  induction xs generalizing op with
  | nil => contradiction
  | cons x xs ih =>
    rw [prune]
    rcases List.mem_cons.mp mem with rfl|m
    · exact insertDominates _ List.mem_cons_self
    obtain ⟨y,hy,dom⟩ := ih m
    obtain ⟨z,hz,dominates⟩ := insertDominates x (List.mem_cons_of_mem _ hy)
    exact ⟨z,hz,dominates.trans dom⟩

def sumCost (ops : List Op) := (ops.map Op.delta).sum
def projects (ops : List Op) (t : Sq) := ∃ a ∈ ops, a.hits t

structure Pool (i : Input) (m : Mask) (b : Int) : Prop where
  funded : ∃ xs : List Op, sumCost xs ≤ b ∧ (∀ x ∈ xs, optional i x) ∧ (∀ t, m t → projects xs t)

variable {i : Input} {m n : Mask} {x : Op} {b c : Int}

theorem Need.pool (h : Need i m b) : Pool i m b := by
  constructor
  induction h with
  | clear ok done => exact ⟨[],ok,by simp,fun t ht => (done t ht).elim⟩
  | @follow m b t op _ _ legal _ _ _ ih =>
    obtain ⟨xs,suff,all,hit⟩ := ih
    refine ⟨op::xs,?_,?_,?_⟩
    · change op.delta + sumCost xs ≤ _; omega
    · intro y hy; rcases List.mem_cons.mp hy with rfl|tail
      · exact legal
      · exact all _ tail
    · intro u hu
      by_cases first : op.hits u
      · exact ⟨_,List.mem_cons_self,first⟩
      obtain ⟨z,hz,ok⟩ := hit u ⟨hu,first⟩
      exact ⟨z,List.mem_cons_of_mem _ hz,ok⟩

theorem Pool.mono (p : Pool i m b) (sub : ∀ t, n t → m t) (le : b≤c) : Pool i n c := by
  obtain ⟨xs,fits,all,hits⟩ := p.funded
  exact ⟨xs,Int.le_trans fits le,all,fun t ht => hits _ (sub t ht)⟩

def noCharge (i : Input) (t : Sq) := ∃ op, optional i op ∧ op.delta=0 ∧ op.hits t

/- extra[mask] stores the cheapest emitted price for that escape mask.
   A witness with a positive cost can be replaced at every step. -/
def minimalExtra (i : Input) (x : Op) :=
  optional i x ∧ ∀ y, optional i y → (∀ t, i.escape t → (x.hits t ↔ y.hits t)) → x.delta ≤ y.delta

theorem cheapExtra (h : optional i x) :
    ∃ y, minimalExtra i y ∧ y.delta ≤ x.delta ∧
      ∀ t, i.escape t → (x.hits t ↔ y.hits t) := by
  suffices gen : ∀ k : Nat, ∀ x, optional i x → x.delta ≤ k →
      ∃ y, minimalExtra i y ∧ y.delta ≤ x.delta ∧
        ∀ t, i.escape t → (x.hits t ↔ y.hits t) from gen x.delta.toNat x h (by omega)
  intro k
  induction k with
  | zero =>
    intro a ha zero
    refine ⟨a,⟨ha,?_⟩,Int.le_refl _,fun _ _ => Iff.rfl⟩
    rintro _ ⟨_,_,_,_,_,rfl⟩ _
    simp only; omega
  | succ k ih =>
    intro a ha limit
    by_cases low : minimalExtra i a
    · exact ⟨a,low,Int.le_refl _,fun _ _ => Iff.rfl⟩
    have cheaper : ∃ y, optional i y ∧ y.delta<a.delta ∧
        ∀ t, i.escape t → (a.hits t ↔ y.hits t) := by
      apply Classical.byContradiction; intro no
      exact low ⟨ha,fun y hy same => Int.le_of_not_gt (fun e => no ⟨y,hy,e,same⟩)⟩
    obtain ⟨y,hy,less,same⟩ := cheaper
    obtain ⟨z,hz,le,equal⟩ := ih y hy (by omega)
    exact ⟨z,hz,by omega,fun t ht => (same t ht).trans (equal t ht)⟩

#print axioms cheapExtra
#print axioms Need.pool
#print axioms pruneDominates
end
end Chess.Generator.Cpp.Cover
