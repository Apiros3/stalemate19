import Stalemate.Generation.Traversal.TraversalCheck
import Stalemate.Generation.Traversal.TraversalPlan

namespace Chess.Generator.Scan.Sprint
open Chess.Cpp Chess.Post Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp Cover
open scoped Geo Plain
open Chess.Cpp.Victim.Exec Plain.Fast
set_option maxHeartbeats 2500000
set_option maxRecDepth 23000

variable {r : Raw} (v : BoardView r)

theorem flatGate {α β : Type} (xs : List α) (p : α → Bool) (g : α → List β) :
    (xs.filter p).flatMap g=xs.flatMap (fun a => if p a then g a else []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

def singletons := cache fun t => squares.filter fun a => decide (a=t)
def spot (a : Sq) := singletons.run a

theorem spot_eq (t : Sq) : spot t=squares.filter fun a => decide (a=t) := by
  simp only [spot,singletons,cache_eq]

def BoardView.side (j : Job) : List Sq :=
  match j with
  | .single t => spot t
  | .pin t => (lineSquares (Match.input r).king t).filter (v.ray t)

theorem BoardView.side_eq (j : Job) :
    v.side j=squares.filter fun a =>
      match j with | .single t => decide (a=t) | .pin t => v.ray t a := by
  cases j with
  | single t => exact spot_eq t
  | pin t =>
    simp only [side,lineSquares_eq,List.filter_filter]
    apply List.filter_congr
    intro a _
    cases h : between a (Match.input r).king t <;> simp [ray,h]

def BoardView.shared (j : Job) : List Sq :=
  match j with
  | .single _ => []
  | .pin _ => (v.side j).filter v.cap.eval

theorem BoardView.shared_eq (j : Job) : v.shared j=match j with
    | .single _ => []
    | .pin t => squares.filter fun u => v.cap.eval u && v.ray t u := by
  cases j <;> simp only [shared,side_eq,List.filter_filter,Bool.and_comm]

def targets (ls : List Sq) (a : Sq) :=
  if ls.isEmpty then spot a else squares.filter fun u => decide (u=a ∨ u∈ls)
theorem targets_eq (ls : List Sq) (a : Sq) :
    targets ls a=squares.filter fun u => decide (u=a ∨ u∈ls) := by
  cases ls <;> simp [targets,spot_eq]

def BoardView.job0 (scope : List Sq) (j : Job) :=
  let shared := v.shared j
  collapse ((v.side j).flatMap fun a =>
    let places := targets shared a
    kinds.flatMap fun z =>
      if works r j z then
        (match j with | .pin _ => kinds | .single _ => [pawn]).flatMap fun y =>
          if permittedAt r a places z y then [v.boxed scope a places z y] else []
      else [])

theorem BoardView.job0_eq (scope : List Sq) (j : Job) :
    v.job0 scope j=v.prepareJob scope j := by
  cases j <;> simp only [job0,side_eq,shared_eq,flatGate,targets_eq,prepareJob]

private def Similar (xs ys : List Offer) := ∀ rest, collapse (xs++rest)=collapse (ys++rest)

private theorem same {xs ys : List Offer} (h : Similar xs ys) : collapse xs=collapse ys := by
  simpa only [List.append_nil] using h []

private theorem pre {xs ys : List Offer} (ls : List Offer) (h : collapse xs=collapse ys) :
    collapse (ls++xs)=collapse (ls++ys) := by
  induction ls with
  | nil => exact h
  | cons l ls ih => simp only [List.cons_append,collapse,ih]

private theorem bindSame {α : Type} (xs : List α) (f g : α → List Offer)
    (h : ∀ x,Similar (f x) (g x)) : Similar (xs.flatMap f) (xs.flatMap g) := by
  intro rest
  induction xs with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.append_assoc,List.append_assoc,h l]
    exact pre _ ih

private theorem doubles (x : Offer) (ls : List Offer) : collapse (x::x::ls)=collapse (x::ls) := by
  rw [collapse]
  split
  · rfl
  · next h =>
    have hit : x∈collapse (x::ls) := by rw [collapse]; split <;> simp_all
    contradiction

private theorem repeatKinds (x : List Offer) (len : x.length≤1) :
    Similar x (kinds.flatMap (fun _ => x)) := by
  intro rest
  rcases x with _|⟨a,_|⟨b,bs⟩⟩
  · rfl
  · simp only [kinds,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,doubles]
  · simp at len

def BoardView.choiceBlock (scope : List Sq) (a : Sq) (places : List Sq) (z y : Kind) : List Offer :=
  if permittedAt r a places z y then [v.boxed scope a places z y] else []

def BoardView.oneBlock (scope : List Sq) (a : Sq) (places : List Sq) (z : Kind) :=
  if places=[a] then v.choiceBlock scope a places z pawn
  else kinds.flatMap (v.choiceBlock scope a places z)

private theorem BoardView.oneBlock_ok (scope : List Sq) (a : Sq) (places : List Sq) (z : Kind) :
    Similar (v.oneBlock scope a places z) (kinds.flatMap (v.choiceBlock scope a places z)) := by
  unfold oneBlock
  split
  · next eq =>
    subst places
    have h : v.choiceBlock scope a [a] z=fun _ => v.choiceBlock scope a [a] z pawn := by
      funext y
      simp only [choiceBlock,permittedAt,boxed,List.all_cons,List.any_cons,List.map_cons,
        List.map_nil,List.any_nil,List.all_nil,if_true]
    rw [h]
    apply repeatKinds
    unfold choiceBlock;split <;> simp
  · exact fun _ => rfl

def BoardView.job1 (scope : List Sq) (j : Job) :=
  let shared := v.shared j
  collapse ((v.side j).flatMap fun a =>
    let places := targets shared a
    kinds.flatMap fun z =>
      if works r j z then
        match j with
        | .single _ => v.choiceBlock scope a places z pawn
        | .pin _ => v.oneBlock scope a places z
      else [])

theorem BoardView.job1_eq (scope : List Sq) (j : Job) :
    v.job1 scope j=v.job0 scope j := by
  apply same
  apply bindSame
  intro a
  apply bindSame
  intro z
  cases j with
  | single t => simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil];exact fun _ => rfl
  | pin t => split
             · exact v.oneBlock_ok _ _ _ _
             · exact fun _ => rfl

def BoardView.rushSimple (budget : Int) :=
  let b := budget-total v.pay
  decide (0≤b) &&
    let scope := Branch.bitOrder.filter v.esc.eval
    search (v.additions scope) (v.assign.map fun j => Thunk.mk fun _ => v.job1 scope j) scope b

theorem BoardView.rushSimple_eq (budget : Int) : v.rushSimple budget=v.simple budget := by
  simp only [rushSimple,simple,v.job1_eq,v.job0_eq]
#print axioms BoardView.rushSimple_eq
end Chess.Generator.Scan.Sprint
