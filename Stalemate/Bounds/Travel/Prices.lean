import Stalemate.Bounds.Travel.Walls
import Stalemate.Generation.Keys.KeyTasks

namespace Chess.Routes
open Kind Ledger Reconstruct Endpoint
structure Packed where
  r : Nat
  n : Nat
  b : Nat
  q : Nat
  k : Nat
  p : Nat

def Packed.bits (x : Packed) : Kind → Nat
  | rook => x.r | knight => x.n | bishop => x.b
  | queen => x.q | king => x.k | pawn => x.p

def Packed.value (x : Packed) (z : Kind) (s : Sq) : Nat :=
  (((x.bits z >>> (16*(8*s.2+s.1))) % 65536)+1)/2

def feeTable (bits : Nat) (s : Sq) := (bits >>> (16*(8*s.2+s.1))) % 65536

def dominates (v w : Potential) : Bool :=
  kinds.all fun k => squares.all fun s => decide (w k s ≤ v k s)

theorem more {v w : Potential} (pass : dominates v w=true) (q : Pos) :
    Keys.sumB q w ≤ bank v q.board := by
  have eq : Keys.sumB q v = bank v q.board := rfl
  rw [←eq]; apply Keys.sumB_mono; intro s hs z _
  have hz : z ∈ kinds := by cases z <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp pass z hz) s hs)

def startTest (v : Potential) (limit : Nat) : Bool :=
  openingPairs.all fun z => decide (v z.1 z.2 ≤ limit)

theorem start_pass {v : Potential} {limit : Nat} (test : startTest v limit = true) :
    OpenBound v limit := by
  intro p k m first ok
  exact of_decide_eq_true (List.all_eq_true.mp test _ (opening_member first ok))

/-- Every field supplied by the optimizer is a suggestion. The checker
    uses its own geometry and arithmetic to test the complete record. -/
structure Priced (Job : Type) where
  plies : Nat
  key : List Int
  a : Nat
  d : Nat
  opening : Nat
  f : Nat
  v : Packed
  jobs : List (Job × Nat)
  lines : List Nat

def Priced.refuted {J : Type} (x : Priced J) : Prop :=
  ¬Realizes x.plies x.key ∧ ∀ depth ≤ x.plies, ∀ p, p=start ∨ p=darkStart →
    scan (fromFields x.key) depth p birth=false

theorem finish {J : Type} {x : Priced J} {points : Nat}
    (fee : safeFee x.key (feeTable x.f) x.a x.d=true)
    (edges : check x.v.value (feeTable x.f)=true)
    (first : startTest x.v.value x.opening=true)
    (need : Required x.key x.v.value points)
    (gap : allowance x.key x.plies x.a x.d x.opening x.v.value < (points : Int)) :
    x.refuted := by
  have no := reject (rate_check edges) fee (start_pass first) need gap
  exact ⟨no,fun _ cap _ init => excluded_scan no init cap⟩

def basics {J : Type} (x : Priced J) (points : Nat) : Bool :=
  safeFee x.key (feeTable x.f) x.a x.d &&
  startTest x.v.value x.opening &&
  decide (allowance x.key x.plies x.a x.d x.opening x.v.value < (points : Int))

abbrev Card := Priced Keys.Job

def goals (x : Card) : Bool :=
  Keys.validPlan x.key x.jobs &&
  dominates x.v.value (Keys.reward x.key x.jobs)

def pricing (x : Card) : Bool :=
  basics x (Keys.demand x.jobs) && check x.v.value (feeTable x.f) && goals x

theorem price_reject {x : Card} (test : pricing x=true) : x.refuted := by
  simp only [pricing,basics,goals,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨fee,first⟩,gap⟩,edges⟩,valid,value⟩ := test
  apply finish fee edges first _ gap
  intro q l g h eq
  rw [←eq] at valid value
  exact Int.le_trans (Keys.demand_bound g h valid) (more value q)

#print axioms price_reject
end Chess.Routes
