import Stalemate.Generation.Traversal.TraversalStatic

namespace Chess.Generator.Scan.Sprint
open Chess.Cpp Chess.Post Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp Cover
open scoped Geo Plain
open Plain.Fast
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {r : Raw} (v : BoardView r)

theorem Field.val {p : Sq → Prop} (f : Field p) (a : Sq) [Decidable (p a)] :
    f.eval a=decide (p a) := Bool.eq_iff_iff.mpr ((f.spec a).trans decide_eq_true_iff.symm)

theorem BoardView.hit (a : Sq) (z : Kind) (t : Sq) :
    v.see a z t=decide ((Match.input r).attack a z t) :=
  Bool.eq_iff_iff.mpr ((v.see_spec a z t).trans decide_eq_true_iff.symm)

theorem BoardView.line (t a : Sq) : v.ray t a=decide ((Match.input r).ray t a) :=
  Bool.eq_iff_iff.mpr ((v.ray_spec t a).trans decide_eq_true_iff.symm)

def BoardView.assign :=
  let pins := pinList r
  (Branch.bitOrder.filter v.pin.eval).map Job.pin ++
  (Branch.bitOrder.filter (fun u => v.cap.eval u && !pins.any (fun t => v.ray t u))).map Job.single

theorem BoardView.assign_eq : v.assign=Geo.jobs r := by
  unfold assign Geo.jobs
  have hp : v.pin.eval=(fun u => decide ((Match.input r).pins u)) := funext fun a => v.pin.val a
  simp only [hp]
  congr 2
  apply List.filter_congr
  intro u _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Field.spec,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    List.any_eq_true,v.ray_spec,decide_eq_true_eq,Input.single]
  rfl

def BoardView.pay (a : Sq) : Int := if v.cap.eval a then Cover.cheap a else 0
theorem BoardView.pay_eq : v.pay=Plain.debit r := by
  funext a
  simp only [pay,v.cap.spec,Plain.debit]

def BoardView.boxed (scope : List Sq) (a : Sq) (places : List Sq) (z y : Kind) : Offer :=
  let c := fun u => if u=a then z else y
  let marks := scope.filter fun t => v.esc.eval t && places.any (fun u => v.see u (c u) t)
  let price := (places.map (fun u => (price u (c u):Int) - v.pay u)).sum
  ⟨marks,price⟩

theorem BoardView.boxed_eq (scope : List Sq) (a : Sq) (places : List Sq) (z y : Kind) :
    v.boxed scope a places z y=Plain.Fast.pack r scope a places z y := by
  simp only [boxed,Plain.Fast.pack,price_eq,v.pay_eq,Field.val,v.hit]

def BoardView.prepareJob (scope : List Sq) (j : Job) :=
  let shared := match j with
    | .single _ => []
    | .pin t => squares.filter fun u => v.cap.eval u && v.ray t u
  collapse (squares.flatMap fun a =>
    if (match j with | .single t => decide (a=t) | .pin t => v.ray t a) then
      let places := squares.filter fun u => decide (u=a ∨ u∈shared)
      kinds.flatMap fun z =>
        if works r j z then
          (match j with | .pin _ => kinds | .single _ => [pawn]).flatMap fun y =>
            if permittedAt r a places z y then [v.boxed scope a places z y] else []
        else []
    else [])

theorem andDec (a b : Prop) [Decidable a] [Decidable b] : decide (a ∧ b)=(decide a && decide b) := by
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq,Bool.and_eq_true]

theorem BoardView.prepareJob_eq (scope : List Sq) (j : Job) :
    v.prepareJob scope j=prepared r scope j := by
  cases j <;> simp only [prepareJob,permittedAt_eq,prepared,primary,Plain.Fast.blockers,v.boxed_eq,v.line,Field.val,andDec]

def BoardView.additions (scope : List Sq) : Menu :=
  Thunk.mk fun _ =>
    let free := v.free.get
    collapse (squares.flatMap fun a => kinds.flatMap fun z =>
      if free.eval a=true ∧ canUse (Match.input r).king a z=true then
        [⟨scope.filter (fun t => v.see a z t),price a z⟩]
      else [])

theorem BoardView.additions_eq (scope : List Sq) :
    v.additions scope=Plain.Fast.optional r scope := by
  simp only [additions,Plain.Fast.optional,group,Plain.extras,List.map_flatMap,canUse_eq,price_eq,Field.spec,v.hit]
  apply congrArg Thunk.mk
  funext _
  congr 1
  apply congrArg (fun p => squares.flatMap p)
  funext a
  apply congrArg (fun p => kinds.flatMap p)
  funext z
  split <;> rfl

def BoardView.simple (budget : Int) :=
  let b := budget-total v.pay
  decide (0≤b) &&
    let scope := Branch.bitOrder.filter v.esc.eval
    search (v.additions scope) (v.assign.map fun j => Thunk.mk fun _ => v.prepareJob scope j) scope b

theorem BoardView.simple_eq (budget : Int) : v.simple budget=quick r budget := by
  have hs : Branch.bitOrder.filter v.esc.eval=active ⟨(Match.input r).escape,Geo.dEscape r⟩ := by
    apply List.filter_congr
    exact fun t _ => v.esc.val t
  simp only [simple,quick,v.pay_eq,hs,v.assign_eq,v.additions_eq,v.prepareJob_eq]

#print axioms BoardView.simple_eq
end Chess.Generator.Scan.Sprint
