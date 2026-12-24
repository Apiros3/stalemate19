import Stalemate.Generation.Shared.SharedChecks

namespace Chess.Generator.Scan.Sprint
open Chess.Cpp Chess.Post Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp Cover
open scoped Geo Plain
open Chess.Cpp.Victim.Exec Plain.Fast
set_option maxHeartbeats 3000000
set_option maxRecDepth 23000

variable {r : Raw} (v : BoardView r)

def BoardView.pocket (scope : List Sq) (t : Sq) : Menu :=
  Thunk.mk fun _ =>
    let free := v.free.get
    collapse ((aimPairs.run t).flatMap fun (a,z) =>
      if free.eval a=true ∧ canUse (Match.input r).king a z=true ∧ v.see a z t=true then
        [⟨scope.filter (fun q => v.see a z q),price a z⟩]
      else [])

private theorem sameAny {α : Type} (xs : List α) (f g : α → Bool) (h : ∀ x,f x=g x) :
    xs.any f=xs.any g := by rw [funext h]

theorem BoardView.pocket_eq (scope : List Sq) (t : Sq) (test : Offer → Bool) :
    (v.pocket scope t).get.any (fun o => o.marks.contains t && test o) =
    (v.additions scope).get.any (fun o => o.marks.contains t && test o) := by
  simp only [pocket,additions,Thunk.get,Plain.Fast.alternatives,aimPairs,cache_eq,flatGate,allPairs,
    List.flatMap_assoc,List.flatMap_map,Function.comp_apply,List.any_flatMap]
  apply sameAny
  intro a
  apply sameAny
  intro z
  by_cases h : v.see a z t=true
  · simp only [v.directAim_of_see t a z h,if_true,h,and_true]
  · have miss : (scope.filter (fun q => v.see a z q)).contains t=false := by simp [h]
    simp only [h,Bool.false_eq_true,and_false,if_false]
    split <;> split <;> simp only [List.any_cons,List.any_nil,miss,Bool.false_and,Bool.or_false]

abbrev Rack := Thunk (Box Menu)
@[noinline] def BoardView.pockets (scope : List Sq) : Rack := Thunk.mk fun _ => cache (v.pocket scope)

def close (all : Rack) : Nat → List Sq → Int → Bool
  | 0, _, _ => false
  | fuel+1, xs, b =>
    if b<0 then false else
    match xs.head? with
    | none => true
    | some t => ((all.get).run t).get.any fun o =>
      o.marks.contains t && (decide (o.cost ≤ b) &&
        close all fuel (residual xs o) (b-o.cost))

theorem BoardView.close_eq (scope : List Sq) (n : Nat) (xs : List Sq) (b : Int) :
    close (v.pockets scope) n xs b=Plain.Fast.finish (v.additions scope) n xs b := by
  induction n generalizing xs b with
  | zero => rfl
  | succ n ih =>
    have he : (v.pockets scope).get.run=v.pocket scope := cache_eq _
    rw [close,Plain.Fast.finish]
    split
    · rfl
    · cases xs.head? with
      | none => rfl
      | some t => simp only [he,ih,v.pocket_eq,Bool.and_assoc]

def rushSettle (all : Rack) : List Menu → List Sq → Int → Bool
  | [], xs, b => close all (xs.length+1) xs b
  | menu::tail, xs, b => menu.get.any fun o =>
    decide (0≤o.cost ∧ o.cost≤b) && rushSettle all tail (residual xs o) (b-o.cost)

theorem BoardView.settle_eq (scope : List Sq) (menus : List Menu) (xs : List Sq) (b : Int) :
    rushSettle (v.pockets scope) menus xs b=search (v.additions scope) menus xs b := by
  induction menus generalizing xs b with
  | nil => rw [rushSettle,Plain.Fast.search,v.close_eq]
  | cons m ms ih => simp only [rushSettle,Plain.Fast.search,ih]

def BoardView.rapidSimple (budget : Int) :=
  let b := budget-total v.pay
  decide (0≤b) &&
    let scope := Branch.bitOrder.filter v.esc.eval
    rushSettle (v.pockets scope) (v.assign.map fun j => Thunk.mk fun _ => v.job1 scope j) scope b

theorem BoardView.rapidSimple_eq (budget : Int) : v.rapidSimple budget=v.simple budget := by
  simp only [rapidSimple,simple,v.settle_eq,v.job1_eq,v.job0_eq]
#print axioms BoardView.rapidSimple_eq
end Chess.Generator.Scan.Sprint
