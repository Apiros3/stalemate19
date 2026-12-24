import Stalemate.Generation.Cover.CoverSolve
namespace Chess.Generator.Cpp.Cover
open Ledger Endpoint Kind Reconstruct
noncomputable section

def Dominates (a b : Op) := a.delta ≤ b.delta ∧ ∀ t, b.hits t → a.hits t

theorem Dominates.refl (a : Op) : Dominates a a := ⟨Int.le_refl _,fun _ h => h⟩
theorem Dominates.trans {a b c : Op} (x : Dominates a b) (y : Dominates b c) : Dominates a c :=
  ⟨Int.le_trans x.1 y.1,fun t h => x.2 t (y.2 t h)⟩

/-- Only finite, decidable mandatory options are compared by the pruning pass.
    The abstract witnesses in Search may still use ordinary predicates. -/
structure Candidate where
  op : Op
  see : DecidablePred op.hits
  bound : ∀ t, op.hits t → t ∈ squares

attribute [instance] Candidate.see

instance decDominates (a b : Candidate) : Decidable (Dominates a.op b.op) :=
  decidable_of_iff (a.op.delta ≤ b.op.delta ∧ ∀ t ∈ squares, b.op.hits t → a.op.hits t)
    ⟨fun ⟨le,sub⟩ => ⟨le,fun t h => sub t (b.bound t h) h⟩,
      fun ⟨le,sub⟩ => ⟨le,fun t _ => sub t⟩⟩

def insert (x : Candidate) : List Candidate → List Candidate
  | [] => [x]
  | y::ys =>
    if Dominates y.op x.op then y::ys
    else if Dominates x.op y.op then insert x ys
    else y::insert x ys

def prune : List Candidate → List Candidate
  | [] => []
  | x::xs => insert x (prune xs)

theorem insertDominates (x : Candidate) {op : Candidate} {xs : List Candidate} (mem : op ∈ x::xs) :
    ∃ a ∈ insert x xs, Dominates a.op op.op := by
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
    · have inside : op=y ∨ op ∈ x::ys := by
        rcases List.mem_cons.mp mem with e|tail
        · exact .inr (List.mem_cons.mpr (.inl e))
        rcases List.mem_cons.mp tail with e|h
        · exact .inl e
        exact .inr (List.mem_cons_of_mem _ h)
      rcases inside with rfl|inside
      · exact ⟨_,List.mem_cons_self,.refl _⟩
      obtain ⟨z,hz,dom⟩ := ih inside
      exact ⟨_,List.mem_cons_of_mem _ hz,dom⟩

theorem pruneDominates {op : Candidate} {xs : List Candidate} (mem : op ∈ xs) :
    ∃ a ∈ prune xs, Dominates a.op op.op := by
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

theorem optional.readable (h : optional i x) : Nonempty (DecidablePred x.hits) := by
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  exact ⟨fun _ => by dsimp; infer_instance⟩

theorem Need.pool (h : Need i m b) : Pool i m b := by
  constructor
  induction h with
  | clear ok done => exact ⟨[],ok,by simp,fun t ht => (done t ht).elim⟩
  | @follow m b t op _ _ legal _ _ _ ih =>
    obtain ⟨xs,suff,all,hit⟩ := ih
    refine ⟨op::xs,?_,?_,?_⟩
    · change op.delta + sumCost xs ≤ _; arith
    · intro y hy; rcases List.mem_cons.mp hy with rfl|tail
      · exact legal
      · exact all _ tail
    · intro u hu
      obtain ⟨d⟩ := optional.readable legal
      by_cases first : op.hits u
      · exact ⟨_,List.mem_cons_self,first⟩
      obtain ⟨z,hz,ok⟩ := hit u ⟨hu,first⟩
      exact ⟨z,List.mem_cons_of_mem _ hz,ok⟩

theorem Pool.mono (p : Pool i m b) (sub : ∀ t, n t → m t) (le : b≤c) : Pool i n c := by
  obtain ⟨xs,fits,all,hits⟩ := p.funded
  exact ⟨xs,Int.le_trans fits le,all,fun t ht => hits _ (sub t ht)⟩

def noCharge (i : Input) (t : Sq) := ∃ op, optional i op ∧ op.delta=0 ∧ op.hits t

/-- Optional pieces are determined by a square and a kind. -/
def decOptionalExists (i : Input) (p : Op → Prop)
    (test : ∀ a z, Decidable (p ⟨i.attack a z,defenderPrice a z⟩)) :
    Decidable (∃ op, optional i op ∧ p op) := by
  letI := test
  exact decidable_of_iff (∃ a ∈ squares, ∃ z, i.free a ∧ ¬Unscreenable z a i.king ∧
    p ⟨i.attack a z,defenderPrice a z⟩)
    ⟨fun ⟨a,h,z,hf,hs,t⟩ => ⟨_,⟨a,h,z,hf,hs,rfl⟩,t⟩,
      by rintro ⟨_,⟨a,h,z,hf,hs,rfl⟩,t⟩; exact ⟨a,h,z,hf,hs,t⟩⟩

instance decNoCharge (i : Input) (t : Sq) : Decidable (noCharge i t) :=
  decOptionalExists i (fun op => op.delta=0 ∧ op.hits t) (fun _ _ => by dsimp; infer_instance)

/- extra[mask] stores the cheapest emitted price for that escape mask.
   A witness with a positive cost can be replaced at every step. -/
def minimalExtra (i : Input) (x : Op) :=
  optional i x ∧ ∀ y, optional i y → (∀ t, i.escape t → (x.hits t ↔ y.hits t)) → x.delta ≤ y.delta

theorem cheapExtra (h : optional i x) :
    ∃ y, minimalExtra i y ∧ y.delta ≤ x.delta ∧
      ∀ t, i.escape t → (x.hits t ↔ y.hits t) := by
  suffices gen : ∀ k : Nat, ∀ x, optional i x → x.delta ≤ k →
      ∃ y, minimalExtra i y ∧ y.delta ≤ x.delta ∧
        ∀ t, i.escape t → (x.hits t ↔ y.hits t) from gen x.delta.toNat x h (by arith)
  intro k
  induction k with
  | zero =>
    intro a ha zero
    refine ⟨a,⟨ha,?_⟩,Int.le_refl _,fun _ _ => Iff.rfl⟩
    rintro _ ⟨_,_,_,_,_,rfl⟩ _
    simp only; arith
  | succ k ih =>
    intro a ha limit
    obtain ⟨da⟩ := optional.readable ha
    let cheaper := fun y : Op => y.delta<a.delta ∧
      ∀ t ∈ squares, i.escape t → (a.hits t ↔ y.hits t)
    have decideCheaper : Decidable (∃ y, optional i y ∧ cheaper y) :=
      decOptionalExists i cheaper (fun _ _ => by unfold cheaper; dsimp; infer_instance)
    cases decideCheaper with
    | isFalse no =>
      refine ⟨a,⟨ha,?_⟩,Int.le_refl _,fun _ _ => Iff.rfl⟩
      intro y hy same
      exact Int.le_of_not_gt (fun e => no ⟨y,hy,e,fun t _ => same t⟩)
    | isTrue found =>
      obtain ⟨y,hy,less,agree⟩ := found
      have same := fun t (h : i.escape t) => agree t h.1 h
      obtain ⟨z,hz,le,equal⟩ := ih y hy (by arith)
      exact ⟨z,hz,by arith,fun t ht => (same t ht).trans (equal t ht)⟩

#print axioms cheapExtra
#print axioms Need.pool
#print axioms pruneDominates
end
end Chess.Generator.Cpp.Cover
