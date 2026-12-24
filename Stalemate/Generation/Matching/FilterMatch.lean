import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Filters.FilterWeighted

/-! matching.h. Each candidate specifies a final man and square. A chosen
    payment is a quiet move, a link to a particular victim, or neither
    when the route costs zero. The identity sets for the two sides are
    disjoint by construction. -/
namespace Chess.Post.Match
open Ledger Endpoint Generator.Cpp Generator.Cpp.Cover
noncomputable section

inductive Request where
  | block (x : Sq)
  | pin (y : Sq)
  | escape (x : Sq)
  deriving DecidableEq

structure Pay where
  who : Tag
  x : Sq
  kind : Kind
  moves : Nat
  victim : Option Sq
  cost : Nat
  opens : Bool
  deriving DecidableEq

def Pay.quiet (a : Pay) := 0<a.moves ∧ a.victim=none
instance (a : Pay) : Decidable a.quiet := by unfold Pay.quiet; infer_instance
def Pay.quietCost (a : Pay) : Nat := if a.quiet then 1 else 0

def Pay.separate (a b : Pay) :=
  a.who≠b.who ∧ a.x≠b.x ∧ ∀ v, a.victim=some v → b.victim≠some v

theorem symmetric {a b : Pay} (h : a.separate b) : b.separate a :=
  ⟨h.1.symm,h.2.1.symm,fun v occ other => h.2.2 v other occ⟩

structure Table where
  i : Input
  forbidden : Mask
  jobs : List Request
  admissible : Pay → Prop
  drops : Nat
  forbiddenDec : DecidablePred forbidden

attribute [instance] Table.forbiddenDec

def Table.available (p : Table) (x : Sq) :=
  ¬p.i.friends x ∧ ¬p.forbidden x ∧ ¬Hidden p.i.king p.i.pins x

def Table.ray (p : Table) (y x : Sq) :=
  p.i.ray y x ∧ p.available x

def Table.hit (p : Table) (a : Pay) : Request → Prop
  | .block x => a.x=x
  | .pin y => p.ray y a.x ∧ p.i.align y a.kind
  | .escape t => p.i.attack a.x a.kind t

def Table.needed (p : Table) : Request → Prop
  | .block x => p.i.caps x
  | .pin y => p.i.pins y
  | .escape t => p.i.escape t

def Table.priced (p : Table) : Request → Prop
  | .block x => x.2<6
  | .pin y => ∀ x, p.ray y x → ¬p.i.caps x ∧ x.2<6
  | .escape _ => False

instance (p : Table) (x : Sq) : Decidable (p.available x) := by
  unfold Table.available
  infer_instance

instance (p : Table) (y x : Sq) : Decidable (p.ray y x) := by
  unfold Table.ray
  infer_instance

instance (p : Table) (a : Pay) (t : Request) : Decidable (p.hit a t) := by
  cases t <;> simp only [Table.hit] <;> infer_instance

/-- A pin ray only reaches squares on the board. -/
instance (p : Table) (t : Request) : Decidable (p.priced t) := by
  cases t with
  | block => unfold Table.priced; infer_instance
  | escape => unfold Table.priced; infer_instance
  | pin y =>
    exact decidable_of_iff (∀ x ∈ squares, p.ray y x → ¬p.i.caps x ∧ x.2<6)
      ⟨fun test x h => test x h.1.1.1 h,fun test x _ h => test x h⟩

def Table.count (p : Table) (ts : List Request) :=
  (ts.filter fun t => decide (p.priced t)).length

def Table.next (p : Table) (a : Pay) (ts : List Request) :=
  ts.filter fun t => decide (¬p.hit a t)

structure Geometry (p : Table) (q : Pos) : Prop where
  valid : Cover.Valid p.i q
  layout : ∀ t, t ∈ p.jobs ↔ p.needed t
  once : p.jobs.Nodup
  safe : ∀ x, alive q x → ¬p.forbidden x

variable {p : Table} {q : Pos} {a b : Pay} {ts : List Request}
  {xs ys : List Pay} {t u : Request}

theorem Geometry.unique (h : Geometry p q)
    (tq : t∈p.jobs) (uq : u∈p.jobs) (pt : p.priced t) (pu : p.priced u)
    (ht : p.hit a t) (hu : p.hit a u) : t=u := by
  have tc := (h.layout _).mp tq
  have uc := (h.layout _).mp uq
  cases t <;> cases u <;> simp only [Table.hit,Table.priced,Table.needed] at * <;> try contradiction
  · exact congrArg _ (ht.symm.trans hu)
  · exact (pu _ hu.1).1 (ht.symm ▸ tc) |>.elim
  · exact (pt _ ht.1).1 (hu.symm ▸ uc) |>.elim
  · exact congrArg _ (h.valid.raysApart tc uc ht.1.1 hu.1.1)

structure Valid (p : Table) (a : Pay) : Prop where
  admitted : p.admissible a
  location : p.available a.x
  legal : authentic a.x a.kind a.who
  nocheck : ¬Unscreenable a.kind a.x p.i.king
  low : a.x.2<6 → 0<a.moves
  opens : a.opens=true → a.quiet
  link : a.victim≠none → 0<a.moves
  zero : a.victim=none → a.cost=0

def Covers (p : Table) (xs : List Pay) (ts : List Request) :=
  ∀ t ∈ ts, ∃ a ∈ xs, p.hit a t

theorem remove (h : Covers p (a::xs) ts) :
    Covers p xs (p.next a ts) := by
  intro t mem
  obtain ⟨prior,no⟩ := List.mem_filter.mp mem
  obtain ⟨b,whereAt,yes⟩ := h _ prior
  rcases List.mem_cons.mp whereAt with e|later
  · subst b; exact (of_decide_eq_true no yes).elim
  · exact ⟨_,later,yes⟩

theorem toll (g : Geometry p q) (v : Valid p a)
    (sub : ts ⊆ p.jobs) (nd : ts.Nodup) :
    p.count ts ≤ p.count (p.next a ts) + a.moves := by
  let picked t := decide (p.priced t ∧ p.hit a t)
  have decomp : p.count ts = p.count (p.next a ts) + (ts.filter picked).length := by
    clear sub nd
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      by_cases e : p.priced t <;> by_cases h : p.hit a t <;>
        simp [Table.count,Table.next,picked,e,h] at ih ⊢ <;> arith
  have on := nd.sublist (List.filter_sublist (p:=picked))
  have look : ∀ t ∈ ts.filter picked, t ∈ p.jobs ∧ p.priced t ∧ p.hit a t := by
    intro t h
    obtain ⟨mem,yes⟩ := List.mem_filter.mp h
    exact ⟨sub mem,of_decide_eq_true yes⟩
  suffices n : (ts.filter picked).length ≤ a.moves by arith
  generalize ts.filter picked=ps at on look ⊢
  cases ps with
  | nil => simp
  | cons t ps =>
    obtain ⟨tm,tp,th⟩ := look t List.mem_cons_self
    cases ps with
    | nil =>
      change 0<a.moves
      apply v.low
      cases t with
      | block x => change a.x=x at th; rw [th];exact tp
      | pin y => exact (tp a.x th.1).2
      | escape => exact False.elim tp
    | cons u rest =>
      obtain ⟨um,up,uh⟩ := look u (List.mem_cons_of_mem _ List.mem_cons_self)
      have same := g.unique tm um tp up th uh
      exact ((List.nodup_cons.mp on).1 (by simp [same])).elim

theorem charge (g : Geometry p q) (v : ∀ a ∈ xs, Valid p a)
    (sub : ts ⊆ p.jobs) (nd : ts.Nodup) (cov : Covers p xs ts) :
    p.count ts ≤ (xs.map Pay.moves).sum := by
  induction xs generalizing ts with
  | nil =>
    cases ts with
    | nil => exact Nat.le_refl _
    | cons t ts => obtain ⟨_,bad,_⟩ := cov t List.mem_cons_self; contradiction
  | cons a xs ih =>
    have pay := toll g (v _ List.mem_cons_self) sub nd
    have rest := ih (fun x hx => v _ (List.mem_cons_of_mem _ hx))
      (fun _ h => sub (List.mem_filter.mp h).1) (nd.sublist List.filter_sublist) (remove cov)
    rw [List.map_cons,List.sum_cons]
    unfold Table.next at pay
    arith

#print axioms charge
end
end Chess.Post.Match
