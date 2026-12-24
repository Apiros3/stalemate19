import Stalemate.Generation.Traversal.TraversalGeo

namespace Chess.Generator.Scan.Sprint
open Chess.Cpp Chess.Post Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp Cover
open scoped Geo Plain Chess.Generator.Scan
open Chess.Post.Check Chess.Cpp.Victim.Exec
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

/-- Memoization by piece type without relying on its external encoding. -/
structure Kinds (α : Type) where
  p : α
  n : α
  b : α
  r : α
  q : α
  k : α

@[noinline] def byKind {α : Type} (f : Kind → α) : Kinds α :=
  ⟨f pawn, f knight, f bishop, f rook, f queen, f king⟩

def Kinds.run {α : Type} (v : Kinds α) : Kind → α
  | .pawn => v.p
  | .rook => v.r
  | .knight => v.n
  | .bishop => v.b
  | .queen => v.q
  | .king => v.k

theorem byKind_eq {α : Type} (f : Kind → α) : (byKind f).run=f := by
  funext z
  cases z <;> rfl

@[noinline] def kindTable {α : Type} (g : Kind → Sq → α) := byKind fun z => cache (g z)
def prices := kindTable (fun z a => defenderPrice a z)
def price (a : Sq) (z : Kind) := (prices.run z).run a

theorem price_eq (a : Sq) (z : Kind) : price a z=defenderPrice a z := by
  simp only [price,prices,kindTable,byKind_eq,cache_eq]

def screened (z : Kind) (a k : Sq) :=
  decide (z=pawn ∨ z=knight ∨ Near a k) && attacks (fun _ => none) black z a k

theorem screened_eq (z : Kind) (a k : Sq) : screened z a k=true ↔ Unscreenable z a k := by
  simp only [screened,Unscreenable,Bool.and_eq_true,decide_eq_true_eq,and_comm]

def canUse (k a : Sq) (z : Kind) := !screened z a k
theorem canUse_eq (k a : Sq) (z : Kind) : canUse k a z=true ↔ ¬Unscreenable z a k := by
  simp only [canUse,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,screened_eq]

def permittedAt (r : Raw) (a : Sq) (xs : List Sq) (z y : Kind) :=
  xs.all fun u => canUse (Match.input r).king u (if u=a then z else y)

theorem permittedAt_eq (r : Raw) (a : Sq) (xs : List Sq) (z y : Kind) :
    permittedAt r a xs z y=Plain.Fast.safe r a xs z y := by
  apply Bool.eq_iff_iff.mpr
  simp only [permittedAt,Plain.Fast.safe,List.all_eq_true,canUse_eq,decide_eq_true_eq]

local instance tell (a : Sq) (z : Kind) (u : Tag) : Decidable (authentic a z u) := by
  cases u <;> simp only [authentic] <;> infer_instance

def allowedTags := kindTable fun z a => tags.filter fun u => decide (authentic a z u)
def candidates (a : Sq) (z : Kind) := (allowedTags.run z).run a

theorem candidates_eq (a : Sq) (z : Kind) :
    candidates a z=tags.filter (fun u => decide (authentic a z u)) := by
  simp only [candidates,allowedTags,kindTable,byKind_eq,cache_eq]

def accepted (r : Raw) (f : Metric) (a : Sq) (z : Kind) (u : Tag) :=
  canUse (Match.input r).king a z && decide (u=none → f.promo≤f.cost a z u)

theorem byTags {α : Type} (r : Raw) (f : Metric) (a : Sq) (z : Kind)
    (guard : Tag → Bool) (result : Tag → List α) :
    (candidates a z).flatMap (fun u => if accepted r f a z u && guard u then result u else []) =
    tags.flatMap (fun u => if eligible r f a z u && guard u then result u else []) := by
  rw [candidates_eq]
  generalize tags=l
  induction l with
  | nil => rfl
  | cons u us ih =>
    by_cases h : authentic a z u
    · simp only [List.filter_cons,decide_eq_true_eq,h,if_true,List.flatMap_cons,ih]
      congr 1
      simp only [accepted,eligible,Bool.and_eq_true,decide_eq_true_eq,canUse_eq,h,true_and]
    · simp only [List.filter_cons,decide_eq_true_eq,h,if_false,List.flatMap_cons,ih]
      simp only [h,eligible,
        decide_eq_true_eq,Bool.and_eq_true,false_and,if_false,List.nil_append]

end Chess.Generator.Scan.Sprint
