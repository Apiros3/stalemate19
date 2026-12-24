import Stalemate.Generation.Shared.SharedSame
namespace Chess.Generator.Scan.Sprint
open Chess.Kind Ledger Endpoint Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp Chess.Post
open Rapid Cover Check
open scoped Geo Plain
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
variable {a b : Raw} (h : Match.input a=Match.input b)
include h
private theorem eqEnter (f : Metric) : enter a f=enter b f := by
  funext s z t r
  simp only [enter,Check.debit,h]

private theorem eqChoice (f : Metric) (filter : Sq → Kind → Tag → Bool) (xs : List Sq) :
    Check.pool a f filter xs = Check.pool b f filter xs := by
  have he (t z u) : eligible a f t z u=eligible b f t z u := by
    apply Bool.eq_iff_iff.mpr; simp only [eligible,decide_eq_true_eq,h]
  induction xs with
  | nil => rfl
  | cons t xs ih => simp only [Check.pool,eqEnter h,ih,he]

private theorem eqRequired (f : Metric) (j : Job) : Check.required a f j=Check.required b f j := by
  cases j <;> simp only [Check.required,eqChoice h,h]

private theorem eqLayout (f : Metric) (jobs : List Job) (budget : Int) :
    Check.build a f jobs budget=Check.build b f jobs budget := by
  induction jobs generalizing budget with
  | nil => rfl
  | cons j js ih => simp only [Check.build,Check.group,ih,eqRequired h]

theorem eqPruned (f : Metric) (paid : Bool) (budget : Int) :
    Check.pruned a f paid budget=Check.pruned b f paid budget := by
  have de : Check.debit a f=Check.debit b f := by funext u; simp only [Check.debit,h]
  simp only [Check.pruned,eqLayout h,de,Geo.jobs_eq,Check.beginAt,Check.extras,eqChoice h,h]

end
theorem sameDelta (x : Run) (cs : Option Bool) (sub : List Sq) (u n m : Nat) :
    Tables.rowDelta (x.row n cs sub u)=Tables.rowDelta (x.row m cs sub u) := by
  funext s
  have e := fixedField x cs sub u u n m
  have re : ∀ y, index (corner white y)<16 := by decide
  have rook (y : Bool) := e (index (corner white y)) (by have := re y; omega) (by have := re y;omega)
  have abs : (decide (s∈origins) && decide (getF (x.row n cs sub u) (index s) < 0)) =
             (decide (s∈origins) && decide (getF (x.row m cs sub u) (index s) < 0)) := by
    by_cases hs : s∈origins
    · have := origin_index s hs;rw [e _ (by omega) (by omega)]
    · simp [hs]
  simp only [Tables.rowDelta,abs,modeOf, e 16 (by decide) (by decide),rook]
#print axioms sameDelta
#print axioms eqPruned
end Chess.Generator.Scan.Sprint
