import Stalemate.Generation.Scan.ScanEnd
import Stalemate.Generation.Scan.ScanGeometry
import Stalemate.Search.Victims.VictimMemo
/-! Numerical guards in plans and serialization. The bit order for both
    masks is the same one used by the archive reader. -/
namespace Chess.Generator.Scan
open Kind Ledger Endpoint Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp
open scoped Geo
namespace Run
variable (x : Run) (k t : Sq) (sub : List Sq) (p r : Mask)
scoped instance dGratis (a : Sq) : Decidable (gratis k t a) := by
  unfold gratis; split <;> infer_instance
scoped instance dDue [DecidablePred p] : Decidable (dueLine k t p) :=
  decidable_of_iff (¬∃ a ∈ squares, between a k t=true ∧ (p a ∨ gratis k t a))
    (by simp only [dueLine,line,and_assoc])
scoped instance dAllCostly : Decidable (allCostly k t) :=
  decidable_of_iff (∀ a ∈ squares, between a k t=true → costly a)
    (by simp only [allCostly,line,and_imp])
scoped instance dAllAway : Decidable (allAway k t) :=
  decidable_of_iff (∀ a ∈ squares, between a k t=true → 2≤a.2)
    (by simp only [allAway,line,and_imp])

def pinD (full : Bool) (k : Sq) (p : Mask) [DecidablePred p] (t : Sq) : Int :=
  if dueLine k t p then
    if full then 1 + (if allCostly k t then 1 else 0)
    else if allAway k t then 1 else 0
  else 0

theorem pinD_eq (full : Bool) [DecidablePred p] : pinD full k p = pinBill full k p := by
  funext u; unfold pinD pinBill flag; congr 4

def billD (full : Bool) (k : Sq) (p r : Mask) [DecidablePred p] [DecidablePred r] : Int :=
  capD p + (if full then taxD p else 0) +
    ((squares.filter fun u => decide (r u)).map (pinD full k p)).sum

theorem billD_eq (full : Bool) [DecidablePred p] [DecidablePred r] :
    billD full k p r = bill full k p r := by
  simp only [billD,bill,capD_eq,taxD_eq,pinD_eq,pinDemand]

def plans (k : Sq) (sub : List Sq) (d u : Nat) : Bool :=
  let bl := block x.s sub
  let req := requested x.s sub
  decide (capD bl + x.s.d + max 0 (x.s.losses-x.s.w) ≤ 9 ∧
    capD bl + d + taxD bl ≤ 9 ∧
    (∀ t ∈ squares, req t → ∀ a ∈ squares, between t k a=true → ¬bl a) ∧
    billD true k bl req + d ≤ 9 ∧
    billD false k bl req + x.s.d + max 0 (x.s.losses-x.s.w) ≤ 9 ∧
    u ≤ x.s.w ∧
    billD false k bl req + x.s.d + max 0 (x.s.losses-x.s.w+u) ≤ 9)

theorem plans_ok {q : Pos} {l : Labels} {u : Nat} (h : PlanGuards q l x.s sub u) :
    x.plans (q.royal white) sub (drops true (signature q l)) u=true := by
  simp only [plans,decide_eq_true_eq,capD_eq,taxD_eq,billD_eq]
  rw [Subsingleton.elim (dBlock x sub) (Cpp.dBlock x.s sub),
    Subsingleton.elim (dReq x sub) (Cpp.dReq x.s sub)]
  exact ⟨h.initial,h.price,fun t _ ht a _ mid => h.hide a ⟨t,ht,mid⟩,
    h.total,h.home,h.spare,h.usedBudget⟩

def pack (p : Mask) [DecidablePred p] :=
  Survivor.encode 64 fun i => decide (p (decodeSq i))

theorem pack_eq [DecidablePred p] : pack p=packMask p := by
  rfl

def row (n : Nat) (cs : Option Bool) (sub : List Sq) (u : Nat) : Raw :=
  (origins.map x.s.output ++ [cm cs,(x.s.w:Int)-(18-(n:Int)),
    pack (requested x.s sub),pack (block x.s sub),
    x.s.d,(drops true (origins.map x.s.output):Int)-x.s.d,u]).toArray

theorem row_eq (n : Nat) (cs : Option Bool) (u : Nat) :
    x.row n cs sub u=fields n cs x.s sub u := by
  simp only [row,pack_eq,fields,tailFields]
  rw [Subsingleton.elim (dBlock x sub) (Cpp.dBlock x.s sub),
    Subsingleton.elim (dReq x sub) (Cpp.dReq x.s sub)]

#print axioms plans_ok
#print axioms row_eq
end Run
end Chess.Generator.Scan
