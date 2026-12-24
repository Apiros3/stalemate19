import Stalemate.Generation.Cover.PlainPlan
namespace Chess.Generator.Scan.Plain.Fast
open Chess.Cpp Chess.Post Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp Cover
open scoped Geo Plain
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

abbrev Menu := Thunk (List Offer)
def optional (row : Raw) (scope : List Sq) : Menu :=
  Thunk.mk fun _ => group scope (extras row)
def mandatory (row : Raw) (scope : List Sq) (j : Job) : Menu :=
  Thunk.mk fun _ => group scope (pool row j)
def finish (all : Menu) : Nat → List Sq → Int → Bool
  | 0, _, _ => false
  | fuel+1, xs, b =>
    if b<0 then false else
    match xs.head? with
    | none => true
    | some t => all.get.any fun o =>
      (o.marks.contains t && decide (o.cost ≤ b)) &&
        finish all fuel (residual xs o) (b-o.cost)
def search (all : Menu) : List Menu → List Sq → Int → Bool
  | [], xs, b => finish all (xs.length+1) xs b
  | menu::tail, xs, b => menu.get.any fun o =>
    decide (0≤o.cost ∧ o.cost≤b) && search all tail (residual xs o) (b-o.cost)

def test (row : Raw) (budget : Int) :=
  let b := budget-total (debit row)
  decide (0≤b) &&
    let scope := active ⟨(Match.input row).escape,Geo.dEscape row⟩
    search (optional row scope) ((Geo.jobs row).map (mandatory row scope)) scope b

theorem finish_eq (row : Raw) (scope : List Sq) (fuel : Nat)
    (s : Left) (sub : active s ⊆ scope) (b : Int) :
    finish (optional row scope) fuel (active s) b=Plain.finish row fuel s b := by
  induction fuel generalizing s b with
  | zero => rfl
  | succ n ih =>
    rw [finish,Plain.finish,pick_head]
    split
    · rfl
    · cases e : (active s).head? with
      | none => rfl
      | some t =>
        have mem := sub (List.mem_of_mem_head? e)
        change (group scope (extras row)).any _=(extras row).any _
        apply group_any
        intro c _
        rw [compiles c mem,←unchanged sub c,ih _ (shrinking sub c)]
        simp [compile]

theorem search_eq (row : Raw) (scope : List Sq) (js : List Job)
    (s : Left) (sub : active s ⊆ scope) (b : Int) :
    search (optional row scope) (js.map (mandatory row scope)) (active s) b=Plain.search row js s b := by
  induction js generalizing s b with
  | nil =>
    rw [List.map_nil,search,Plain.search]
    exact finish_eq row scope _ s sub b
  | cons j js ih =>
    rw [List.map_cons,search,Plain.search]
    change (group scope (pool row j)).any _=(pool row j).any _
    apply group_any
    intro c _
    rw [←unchanged sub c,ih _ (shrinking sub c)]
    rfl

theorem test_eq (row : Raw) (budget : Int) : test row budget=Plain.test row budget := by
  unfold test Plain.test
  dsimp only
  rw [search_eq row _ _ _ (fun _ h => h)]

#print axioms test_eq
end Chess.Generator.Scan.Plain.Fast
