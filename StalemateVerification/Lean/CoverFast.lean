import CoverPrune
namespace Chess.Generator.Cpp.Cover
open Ledger Endpoint Kind Reconstruct
noncomputable section
open scoped Classical

/- The compiler takes the concrete lists emitted by options. Their
   enumeration order is immaterial. The minimum already excludes the
   blocker prepayment, so b decreases by c-precharged. -/
structure Group where
  entries : List Op
  floor : Int

def Group.common (g : Group) (t : Sq) := ∀ x ∈ g.entries, x.hits t
def Group.push (g : Group) (tail : List Group) :=
  if g.entries.length>1 then g::tail else tail

structure Compiled (i : Input) (j : Job) (b : Int) (g : Group) : Prop where
  kept : ∀ x, allowed i j x → x.delta ≤ b → ∃ y ∈ g.entries, Dominates y x
  min : ∀ y ∈ g.entries, g.floor ≤ y.delta
  achieved : ∃ y ∈ g.entries, g.floor = y.delta

inductive Layout (i : Input) : List Job → Int → List Group → Int → Mask → Prop where
  | nil (b : Int) : Layout i [] b [] b (fun _ => False)
  | add {j : Job} {js : List Job} {g : Group} {gs : List Group} {b c : Int} {rest : Mask}
      (group : Compiled i j b g)
      (tail : Layout i js (b-g.floor) gs c rest) :
      Layout i (j::js) b (g.push gs) c (fun t => g.common t ∨ rest t)

inductive Select (i : Input) : List Group → Mask → Int → Prop where
  | endGroups {m : Mask} {b : Int} (pool : Pool i m b) : Select i [] m b
  | use {m : Mask} {b : Int} {g : Group} {gs : List Group} {x : Op}
      (choice : x ∈ g.entries) (fits : x.delta-g.floor ≤ b)
      (next : Select i gs (removes m x.hits) (b-(x.delta-g.floor))) : Select i (g::gs) m b

variable {i : Input} {m n rem : Mask} {x : Op} {b c : Int} {j : Job}
  {js : List Job} {g : Group} {gs : List Group}

theorem pruned {raw : List Op} (all : ∀ x, allowed i j x → x.delta ≤ b → x ∈ raw)
    (same : g.entries=prune raw)
    (min : ∀ y ∈ g.entries, g.floor ≤ y.delta)
    (attained : ∃ y ∈ g.entries, g.floor = y.delta) : Compiled i j b g := by
  refine ⟨?_,min,attained⟩
  intro x hx le
  rw [same]; exact pruneDominates (all x hx le)

theorem Select.mono (ok : Select i gs m b) (sub : ∀ t, n t → m t) (le : b≤c) :
    Select i gs n c := by
  induction ok generalizing n c with
  | endGroups pool => exact .endGroups (pool.mono sub le)
  | use choice fits _ ih =>
    exact .use choice (by omega) (ih (fun t e => ⟨sub t e.1,e.2⟩) (by omega))

theorem Search.optimized (ok : Search i js m b) {d : Int}
    (layout : Layout i js d gs c rem) (enough : b ≤ d) :
    0≤c-(d-b) ∧ Select i gs (removes m rem) (c-(d-b)) := by
  induction ok generalizing d gs c rem with
  | @extras m b tail =>
    cases layout with
    | nil =>
      have live : 0≤b := by cases tail <;> assumption
      exact ⟨by omega,.endGroups (tail.pool.mono (fun _ h => h.1) (by omega))⟩
  | @group m b j js x legal _ fits tail ih =>
    cases layout with
    | @add _ _ g rest _ _ covered step restLayout =>
      obtain ⟨y,hy,dom⟩ := step.kept _ legal (by omega)
      have below := step.min _ hy
      have price := dom.1
      obtain ⟨paid,choices⟩ := ih restLayout (by omega)
      refine ⟨by omega,?_⟩
      unfold Group.push
      split
      · refine .use hy (by omega) (choices.mono ?_ (by omega))
        rintro t ⟨⟨inM,out⟩,miss⟩
        exact ⟨⟨inM,fun h => miss (dom.2 t h)⟩,fun h => out (.inr h)⟩
      · next one =>
        have unique : ∀ z ∈ g.entries, z=y := by
          intro z hz
          cases h : g.entries with
          | nil => rw [h] at hz; contradiction
          | cons w ws =>
            rw [h,List.length_cons] at one
            have no : ws=[] := List.length_eq_zero_iff.mp (by omega)
            rw [h,no] at hz hy
            exact (List.mem_singleton.mp hz).trans (List.mem_singleton.mp hy).symm
        apply choices.mono _ (by omega)
        rintro t ⟨inM,out⟩
        refine ⟨⟨inM,?_⟩,fun h => out (.inr h)⟩
        intro old; apply out; left
        intro z hz; rw [unique z hz]; exact dom.2 t old

#print axioms Search.optimized
end
end Chess.Generator.Cpp.Cover
