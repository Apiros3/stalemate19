import Stalemate.Search.Reserve.ReserveGeo
/-! Sparse breadth-first search. A state carries exactly those squares
    first discovered at the current distance, plus all distances to date. -/
namespace Chess.Cpp.Victim.Exec.Fast
open Ledger Deaths Survivor

structure Queue where
  dist : Array Nat
  fresh : List Sq

def Queue.atSq (d : Queue) (s : Sq) := d.dist[index s]?.getD 99

def put (cost : Nat) (d : Queue) (s : Sq) : Queue :=
  if d.atSq s=99 then ⟨d.dist.setIfInBounds (index s) cost,s::d.fresh⟩ else d

def tryArc (wall : Sq → Bool) (cost : Nat) (d : Queue) (e : Arc) :=
  if d.atSq e.target=99 ∧ e.free wall then put cost d e.target else d

def outgoing (wall : Sq → Bool) (cost : Nat) : List Arc → Queue → Queue
  | [], d => d
  | e::es, d => outgoing wall cost es (tryArc wall cost d e)

def block (a : Sq) (wall : Sq → Bool) (cost : Nat) : List Sq → Queue → Queue
  | [], d => d
  | s::ss,d => block a wall cost ss (outgoing wall cost (dests a s) d)

structure Delta (cost : Nat) (d f : Queue) (hit : Sq → Prop) : Prop where
  width : f.dist.size=64
  fresh : ∀ t, t ∈ f.fresh ↔ t ∈ d.fresh ∨ (t∈squares ∧ d.atSq t=99 ∧ hit t)
  values : ∀ t ∈ squares, ∀ v, f.atSq t=v ↔
    (d.atSq t=v ∧ (d.atSq t≠99 ∨ ¬hit t)) ∨ (d.atSq t=99 ∧ hit t ∧ cost=v)

variable {d f g : Queue} {cost : Nat} {x y z : Sq → Prop}
    {wall : Sq → Bool} {a s : Sq} {e : Arc}

theorem Delta.empty (sz : d.dist.size=64) (none : ∀ t, ¬x t) :
    Delta cost d d x := by
  refine ⟨sz,fun t => ?_,fun t _ v => ?_⟩ <;> simp [none]

local instance (wall : Sq → Bool) (es : List Arc) (t : Sq) :
    Decidable (Fires wall es t) := by unfold Fires; infer_instance

theorem Delta.trans [DecidablePred x] [DecidablePred y] (h : Delta cost d f x) (h' : Delta cost f g y)
    (hz : ∀ t, z t ↔ x t ∨ y t) (small : cost ≠ 99) :
    Delta cost d g z := by
  refine ⟨h'.width,?_,?_⟩
  · intro t
    rw [h'.fresh,h.fresh,hz]
    by_cases on : t∈squares
    · rw [h.values t on]
      by_cases new : d.atSq t=99 <;> by_cases visit : x t <;> simp [new,visit,on,small]
    · simp [on]
  · intro t on v
    simp only [h'.values t on,h.values t on,hz,ne_eq]
    by_cases new : d.atSq t=99 <;> by_cases visit : x t <;> by_cases pass : y t <;>
      simp [new,visit,pass,small]

theorem square_lt {s : Sq} (on : s∈squares) : index s<64 := by
  have h := (mem_squares _).mp on
  unfold index; omega

theorem diff_index {s t : Sq} (on : s∈squares) (ht : t∈squares) (dif : s ≠ t) :
    index s ≠ index t := by
  have h := (mem_squares _).mp on
  have v := (mem_squares _).mp ht
  intro same
  unfold index at same
  apply dif
  apply Prod.ext <;> omega

theorem put_ok (sz : d.dist.size=64) (on : s ∈ squares) :
    Delta cost d (put cost d s) (fun t => s=t) := by
  unfold put
  split
  · next add =>
    refine ⟨by simpa using sz,?_,?_⟩
    · intro t
      simp only [List.mem_cons]
      by_cases same : s=t
      · subst t; simp [on,add]
      · simp [same,Ne.symm same]
    · intro t ht v
      by_cases same : s=t
      · subst t
        have h := square_lt on
        simp [Queue.atSq,Array.getElem?_setIfInBounds,sz,h] at add ⊢
        simp [add]
      · have diff := diff_index on ht same
        simp [Queue.atSq,Array.getElem?_setIfInBounds,diff,Ne.symm diff,same]
  · next fail =>
    refine ⟨sz,fun t => ?_,fun t _ v => ?_⟩ <;> by_cases same : s=t <;> simp_all

theorem try_ok (sz : d.dist.size=64) (on : e.target ∈ squares) :
    Delta cost d (tryArc wall cost d e) (fun t => e.target=t ∧ e.free wall=true) := by
  by_cases free : e.free wall=true
  · have eq : tryArc wall cost d e=put cost d e.target := by
      unfold tryArc put; by_cases h : d.atSq e.target=99 <;> simp [h,free]
    rw [eq]; simpa [free] using put_ok (cost:=cost) sz on
  · rw [tryArc,if_neg (fun h => free h.2)]
    exact .empty sz (fun _ h => free h.2)

theorem outgoing_ok {es : List Arc} (sz : d.dist.size=64)
    (on : ∀ e ∈ es, e.target ∈ squares) (small : cost≠99) :
    Delta cost d (outgoing wall cost es d) (Fires wall es) := by
  induction es generalizing d with
  | nil => exact .empty sz (by simp [Fires])
  | cons e es ih =>
    have a := try_ok (cost:=cost) (wall:=wall) sz (on _ List.mem_cons_self)
    rw [outgoing]
    exact a.trans (ih a.width (fun i h => on i (List.mem_cons_of_mem _ h)))
      (by intro t; simp [Fires]) small

theorem block_ok {ss : List Sq} (sz : d.dist.size=64) (on : ss ⊆ squares)
    (small : cost≠99) :
    Delta cost d (block a wall cost ss d)
      (fun t => ∃ s ∈ ss, edgeOK (fun _ => wall) a s t) := by
  induction ss generalizing d with
  | nil => exact .empty sz (by simp)
  | cons s ss ih =>
    have o := outgoing_ok (wall:=wall) (es:=dests a s) sz (fun i h => legal h) small
    rw [block]
    refine o.trans (ih o.width (fun _ h => on (List.mem_cons_of_mem _ h))) ?_ small
    intro t; simp [fires_iff (on List.mem_cons_self)]

#print axioms block_ok
end Chess.Cpp.Victim.Exec.Fast
