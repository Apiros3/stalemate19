import Stalemate.Generation.Scan.ScanSolve
/-! Each cover option has a fixed price and a fixed effect on the initial
    escape squares. This file proves that these two data suffice along
    every branch of both recursive searches. -/
namespace Chess.Generator.Scan.Plain.Fast
open Chess.Cpp Chess.Post Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp Cover
open scoped Geo Plain
set_option maxHeartbeats 700000
set_option maxRecDepth 15000

structure Offer where
  marks : List Sq
  cost : Int
deriving DecidableEq

def active (s : Left) : List Sq := Branch.bitOrder.filter s.active

theorem pick_head (s : Left) : s.pick=(active s).head? := by
  unfold active Left.pick
  generalize Branch.bitOrder=l
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.find?_cons,List.filter_cons]
    cases s.active u <;> first | exact ih | rfl

def compile (scope : List Sq) (c : Choice) : Offer :=
  ⟨scope.filter (fun u => decide (c.op.hits u)),c.op.delta⟩

def residual (x : List Sq) (o : Offer) := x.filter fun u => !o.marks.contains u

theorem compiles {scope : List Sq} {u : Sq} (c : Choice) (inScope : u∈scope) :
    (compile scope c).marks.contains u = decide (c.op.hits u) := by
  apply Bool.eq_iff_iff.mpr
  simp [compile,inScope]

theorem unchanged {scope : List Sq} {s : Left} (sub : active s ⊆ scope) (c : Choice) :
    active (s.after c)=residual (active s) (compile scope c) := by
  have eq : active (s.after c) = (active s).filter fun u => !decide (c.op.hits u) := by
    unfold active
    rw [List.filter_filter]
    apply List.filter_congr
    intro u _
    apply Bool.eq_iff_iff.mpr
    simp [Left.after,Left.active,removes,and_comm]
  rw [eq,residual]
  exact List.filter_congr fun u hu => by rw [compiles c (sub hu)]

theorem shrinking {scope : List Sq} {s : Left} (sub : active s ⊆ scope) (c : Choice) :
    active (s.after c) ⊆ scope := by
  rw [unchanged sub c]
  intro u hu
  exact sub (List.mem_filter.mp hu).1

def collapse : List Offer → List Offer
  | [] => []
  | x::xs =>
    let rest := collapse xs
    if x∈rest then rest else x::rest

theorem alternatives (xs : List Offer) (f : Offer → Bool) :
    (collapse xs).any f=xs.any f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [collapse,List.any_cons]
    split
    · next mem =>
      rw [←ih]
      cases eq : f x
      · rfl
      · rw [List.any_eq_true.mpr ⟨x,mem,eq⟩];rfl
    · rw [List.any_cons,ih]

def group (scope : List Sq) (choices : List Choice) :=
  collapse (choices.map (compile scope))

theorem group_any {scope : List Sq} (cs : List Choice) (f : Offer → Bool) (g : Choice → Bool)
    (rule : ∀ c∈cs, f (compile scope c)=g c) :
    (group scope cs).any f=cs.any g := by
  rw [group,alternatives,List.any_map]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  apply exists_congr
  intro c
  apply and_congr_right
  intro m
  rw [Function.comp_apply,rule c m]

#print axioms unchanged
#print axioms group_any
end Chess.Generator.Scan.Plain.Fast
