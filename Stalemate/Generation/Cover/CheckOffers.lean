import Stalemate.Constructive.Lists
import Stalemate.Generation.Capture.WeightedCover
/-! Optional cover bids are needed only for the first remaining escape.
    Keep the exact original order while selecting the source and type
    before paying for possible identities. -/
attribute [local simp high] List.finite_filter_eq_nil_iff
namespace Chess.Post.Check.Fast
open Ledger Endpoint Kind Cpp Generator.Cpp Generator.Cpp.Cover
open scoped Chess.Generator.Scan.Geo Chess.Generator.Scan
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

private theorem single {a : Sq} {xs : List Sq} (mem : a∈xs) (nodup : xs.Nodup) :
    xs.filter (fun x => decide (x=a))=[a] := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨skip,rest⟩ := List.nodup_cons.mp nodup
    rw [List.filter_cons]
    split
    · next eq =>
      have same := of_decide_eq_true eq
      subst y
      rw [List.finite_filter_eq_nil_iff.mpr]
      intro x hx
      have ne : x≠a := by intro e;subst x;contradiction
      simp [ne]
    · next ne =>
      apply ih _ rest
      exact (List.mem_cons.mp mem).resolve_left (by intro e;exact ne (decide_eq_true e.symm))

private theorem splice {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x=g x) : xs.flatMap f=xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.flatMap_cons,h x List.mem_cons_self,
      ih (fun t ht => h t (List.mem_cons_of_mem x ht))]

def submitOne (row : Raw) (f : Metric) (a : Sq) (z : Kind) (u : Tag) :=
  if eligible row f a z u && decide (f.low a ≤ f.cost a z u) then [enter row f a z u empty] else []

def onSquare (row : Raw) (f : Metric) (a : Sq) :=
  if (Match.input row).free a then
    kinds.flatMap fun z => tags.flatMap (submitOne row f a z)
  else []

theorem options_eq (row : Raw) (f : Metric) :
    extras row f=squares.flatMap (onSquare row f) := by
  unfold extras
  apply splice
  intro a ha
  rw [single ha squares_once]
  unfold onSquare
  split
  · rw [pool,pool]
    apply splice;intro z _;apply splice;intro u _;simp [submitOne,empty]
  · rfl

def aiming (row : Raw) (f : Metric) (t a : Sq) :=
  if (Match.input row).free a then
    kinds.flatMap fun z =>
      if (Match.input row).attack a z t then tags.flatMap (submitOne row f a z) else []
  else []

theorem aiming_eq (row : Raw) (f : Metric) (t a : Sq) :
    ((onSquare row f a).filter fun g => g.hits t) =
      if (Match.input row).escape t then aiming row f t a else [] := by
  unfold onSquare aiming
  by_cases free : (Match.input row).free a
  · simp only [if_pos free,List.filter_flatMap]
    by_cases esc : (Match.input row).escape t
    · rw [if_pos esc]
      apply splice
      intro z _
      by_cases hit : (Match.input row).attack a z t
      · rw [if_pos hit]
        apply splice
        intro u _
        unfold submitOne
        split <;> simp [enter,empty,esc,hit]
      · rw [if_neg hit,List.flatMap_eq_nil_iff]
        intro u _
        unfold submitOne
        split <;> simp [enter,empty,hit]
    · rw [if_neg esc,List.flatMap_eq_nil_iff]
      intro z _
      rw [List.flatMap_eq_nil_iff]
      intro u _
      unfold submitOne
      split <;> simp [enter,empty,esc]
  · simp [free]

abbrev Table := Victim.Exec.Box (Thunk (List Offer))
@[noinline] def table (row : Raw) (f : Metric) : Table :=
  Victim.Exec.cache fun t => Thunk.mk fun _ =>
    if (Match.input row).escape t then squares.flatMap (aiming row f t) else []

theorem table_eq (row : Raw) (f : Metric) (t : Sq) :
    ((table row f).run t).get=(extras row f).filter (fun g => g.hits t) := by
  rw [table,Victim.Exec.cache_eq,options_eq,List.filter_flatMap]
  change (if (Match.input row).escape t then squares.flatMap (aiming row f t) else [])=_
  by_cases esc : (Match.input row).escape t <;> simp [esc,aiming_eq]

#print axioms table_eq
end Chess.Post.Check.Fast
