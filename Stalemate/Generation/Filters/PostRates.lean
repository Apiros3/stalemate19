import Stalemate.Generation.Filters.PostMetrics
namespace Chess.Post.Tables
open Ledger Kind Cpp Generator.Cpp Reconstruct
variable {δ : Sq → Nat} {strong : Bool} {t : Tag} {s : Sq} {k : Kind}
  {q : Pos} {l r : Labels} {i : Cover.Input} {row : Raw}
  {n : Nat} {cs : Option Bool} {st : GState} {sub : List Sq}

theorem lower (on : s ∈ squares) (high : ∀ t : Sq, 2≤t.2 → δ t=1)
    (g : authentic s k t) (rank : 2≤s.2) (small : s.2<6) :
    1+strong.toNat ≤ rate strong δ s k t := by
  cases t with
  | none => cases strong <;> simp [rate,promo]
  | some o =>
    obtain ⟨orig,mode⟩ := id g
    rcases mode with ⟨rk,rfl⟩|⟨_,rfl,_⟩
    · have np : baseKind o.1 ≠ pawn := by unfold baseKind; repeat first | split | decide
      simp only [rate,if_neg np]
      exact advance_floor on small (high s rank) (Deaths.birth_row orig).1 rk _
    · have pos : 0<pawnD o.1 s := by
        simp only [pawnD]; split <;> (try split) <;> omega
      cases strong <;> simp [rate,pawnRate,high s rank,fee] <;> omega

theorem cheap (on : s ∈ squares) (high : ∀ t : Sq, 2≤t.2 → δ t=1)
    (g : authentic s k t) :
    Cover.cheap s ≤ rate true δ s k t := by
  obtain ⟨lo,hi⟩ := low_table on
  cases t with
  | none => simp [rate,promo]; omega
  | some o =>
    obtain ⟨orig,mode⟩ := id g
    rcases mode with ⟨rk,rfl⟩|⟨_,rfl,_⟩
    · have np : baseKind o.1 ≠ pawn := by unfold baseKind; repeat first | split | decide
      simp only [rate,if_neg np]
      exact low_floor on (Deaths.birth_row orig).1 rk
    · by_cases far : 6≤s.2
      · rw [hi far]; omega
      by_cases rank : 2≤s.2
      · exact Nat.le_trans lo (lower (strong:=true) on high g rank (by omega))
      have many : 4≤pawnD o.1 s := by
        simp only [pawnD]; split <;> (try split) <;> omega
      simp only [rate,if_true,pawnRate,fee]; split <;> omega

theorem fares (strong : Bool) (high : ∀ t : Sq, 2≤t.2 → δ t=1)
    (v : Cover.Valid i q) (people : Persons q l r) :
    Rates (weighted strong δ) i q r := by
  constructor
  · intro a live
    simp only [due,Metric.net,Metric.advance,weighted]
    split
    · next cap =>
      have h := lower (strong:=strong) live.1 high (people.genuine live) (v.caps a cap.1).2.1 cap.2
      omega
    · omega
  · intro a live _
    cases strong
    · exact Nat.zero_le _
    · exact cheap live.1 high (people.genuine live)
  · intro a _ eq
    rw [eq]
    exact Nat.le_refl _

/-- H from the sixteen original columns, before replacing promotion tags
    by missing-victim markers in the death calculation. -/
def rowDelta (row : Raw) (s : Sq) : Nat :=
  let absent := fun o => decide (getF row (index o) < 0)
  let movedRook := match modeOf row with
    | some sh => absent (corner white sh) && decide (s=transit white sh)
    | none => false
  if (decide (s∈origins) && absent s) || movedRook then 0 else 1

theorem missing (pr : Printed n st sub cs q l row) (hs : s∈origins) :
    getF row (index s)<0 ↔ actual q l s=none := by
  rw [getF,raw_field pr.ids hs,Option.getD_some,field_find,actual]
  cases decideAt : findWhite q l s with
  | none => simp
  | some pair =>
    obtain ⟨x,z⟩ := pair
    simp [Reconstruct.encode]; omega

theorem home_table_eq (pr : Printed n st sub cs q l row) :
    rowDelta row=(discount cs (actual q l)).death := by
  funext s
  have missingHere : (s∈origins ∧ getF row (index s)<0) ↔
      (s∈origins ∧ actual q l s=none) :=
    ⟨fun ⟨mem,h⟩ => ⟨mem,(missing pr mem).mp h⟩,fun ⟨mem,h⟩ => ⟨mem,(missing pr mem).mpr h⟩⟩
  have missingRook (sh : Bool) := missing (s:=corner white sh) pr (by cases sh <;> decide)
  simp only [rowDelta,pr.mode,discount,home]
  cases cs <;> simp [missingHere,missingRook]

def metric (strong : Bool) (row : Raw) := weighted strong (rowDelta row)

theorem static (strong : Bool) (pr : Printed n st sub cs q l row) (v : Cover.Valid i q) :
    Static strong (metric strong row) cs q l i := by
  unfold metric
  rw [home_table_eq pr]
  refine ⟨?_,edges strong _ _,fun _ people => fares _ (fun _ h => discount_high h) v people⟩
  simp [scale,weighted]

#print axioms static
end Chess.Post.Tables
