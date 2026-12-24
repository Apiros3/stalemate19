import Stalemate.Generation.Traversal.TraversalCheck

namespace Chess.Generator.Scan.Sprint
open Chess.Cpp Chess.Post Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp Cover
open Chess.Post.Tables Chess.Cpp.Victim.Exec
set_option maxHeartbeats 1800000

namespace Rates

structure Home where
  delta : Sq → Nat
  sites : List Sq

@[noinline] def home (r : Raw) : Home :=
  let v := (cache (rowDelta r)).run
  ⟨v,landings v⟩

theorem home_eq (r : Raw) : home r=⟨rowDelta r,landings (rowDelta r)⟩ := by
  simp only [home,cache_eq]

def rides := kindTable fun k o => cache (Tables.ride k o)
def long := kindTable fun k h => cache (Tables.extra true k h)
def short := kindTable fun k h => cache (Tables.extra false k h)

def standard (strong : Bool) (k : Kind) (o s : Sq) :=
  Tables.fee strong (((rides.run k).run o).run s)
def addend (strong : Bool) (k : Kind) (h s : Sq) :=
  (((if strong then long else short).run k).run h).run s

theorem standard_eq (strong : Bool) (k : Kind) (o s : Sq) :
    standard strong k o s = Tables.direct strong k o s := by
  simp only [standard,rides,kindTable,byKind_eq,cache_eq,Tables.direct]

theorem addend_eq (strong : Bool) (k : Kind) (h s : Sq) :
    addend strong k h s=Tables.extra strong k h s := by
  cases strong <;> simp only [addend,long,short,kindTable,byKind_eq,cache_eq,if_true,
    Bool.false_eq_true,if_false]

def cost (strong : Bool) (v : Home) (s : Sq) (k : Kind) (tag : Tag) :=
  match tag with
  | none => Tables.promo strong
  | some o => if k=pawn then pawnRate strong v.delta o.1 s else
    let δ := v.delta s
    Tables.cheapest (fun h => standard strong k o h - 1 + addend strong k h s + δ)
      (standard strong k o s) v.sites

theorem cost_eq (strong : Bool) (r : Raw) :
    cost strong (home r)=rate strong (rowDelta r) := by
  rw [home_eq]
  funext s k tag
  cases tag <;> simp only [cost,standard_eq,addend_eq,Tables.rate,Tables.value,Tables.visit]

@[noinline] def metric (strong : Bool) (v : Home) : Metric :=
  ⟨cost strong v,1+strong.toNat,1+strong.toNat,Tables.promo strong,
    if strong then Cover.cheap else (fun _ => 0),false⟩

theorem metric_eq (strong : Bool) (r : Raw) : metric strong (home r)=Tables.metric strong r := by
  simp only [metric,Tables.metric,weighted,cost_eq]

end Rates
end Chess.Generator.Scan.Sprint
