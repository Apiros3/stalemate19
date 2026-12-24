import Stalemate.Generation.Filters.FilterBound
import Stalemate.Search.Victims.DeathOpener
namespace Chess.Post
open Ledger Endpoint Generator Generator.Cpp Cpp Kind Reconstruct
noncomputable section

def Ticketed (f : Metric) (amount : Nat) (half : Bool) :=
  f.opening=amount ∧ f.half=half

variable {p q : Pos} {l r : Labels} {ms : List Move}
    {cs : Option Bool} {n : Nat} {st : GState} {sub : List Sq} {f : Metric}
    {k : Nat} {chosen : Mask} {prepaid : Bool} {bound : Int}

theorem opener_grade (people : Persons q l r) {a : Sq} (live : alive q a)
    (op : Victim.Opener (l a).origin) (low : f.grade a (Cover.colourAt q a) (man q r a) ≤ k)
    (short : k<f.opening) :
    sheet f a (Cover.colourAt q a) (l a).origin ≤ k := by
  have shape := people.genuine live
  have possible : (mirrorSq (l a).origin).2=1 ∨
      baseKind (mirrorSq (l a).origin).1=knight := by
    rcases op with rank|eq|eq
    · left; simp [mirrorSq,flipRank,rank]
    · right; rw [eq]; rfl
    · right; rw [eq]; rfl
  have id : man q r a=ticket (l a).origin (Cover.colourAt q a) := by
    simp [man,ticket,people.origin]
  unfold sheet
  rw [← id]
  unfold Metric.grade at low
  split at low
  · omega
  · next someID =>
    cases name : man q r a with
    | none => contradiction
    | some t =>
      have src : t=mirrorSq (l a).origin := by
        rw [id,ticket] at name
        split at name
        · contradiction
        · exact (Option.some.inj name).symm
      rw [name] at shape low
      subst t
      have valid : Cover.colourAt q a=knight ∨ Cover.colourAt q a=pawn := by
        rcases shape.2 with ⟨row,kind⟩|⟨_,kind,_⟩
        · exact .inl (kind.trans (possible.resolve_left (by omega)))
        · exact .inr kind
      simp only [valid,and_true] at low
      split at low
      · split at low <;> omega
      · omega

theorem sheet_sum (people : Persons q l r) (c : Mask) [DecidablePred c] :
    Cover.sumAt c (Fare f q r) =
      Cover.sumAt c (fun t => (sheet f t (Cover.colourAt q t) (l t).origin:Int)) := by
  have e : Fare f q r=(fun t => (sheet f t (Cover.colourAt q t) (l t).origin:Int)) :=
    funext (fare_sheet people f)
  rw [e]

/-- A reusable bridge between the ordinary total and the opening ledger. -/
theorem credit (people : Persons q l r)
    (base : finalCost (sheet f) q l ≤ bound)
    (opening : ∀ (chosen : Mask) [DecidablePred chosen], (∀ a, chosen a → alive q a) →
      ∀ k : Nat, k < f.opening → prepaid=false →
      (∀ t, chosen t → Victim.Opener (l t).origin →
        sheet f t (Cover.colourAt q t) (l t).origin ≤ k) →
      Cover.sumAt chosen (fun t => (sheet f t (Cover.colourAt q t) (l t).origin:Int)) +
        ((f.opening:Int)-k) ≤ bound) :
    Funds f q r prepaid bound := by
  intro c _ sub k pre marks
  rw [sheet_sum people]
  by_cases full : f.opening≤k
  · rw [Int.max_eq_left (by omega : ((f.opening:Int)-k) ≤ 0),Int.add_zero]
    apply Int.le_trans _ base
    unfold finalCost Cover.sumAt
    apply mono_total
    intro a _
    by_cases chosen : c a
    · simp [chosen,sub a chosen]
    · simp only [if_neg chosen]; split <;> omega
  · rw [Int.max_eq_right (by omega : (0:Int) ≤ ((f.opening:Int)-k))]
    apply opening c sub k (by omega) (by cases prepaid <;> simp_all)
    exact fun t hit op => opener_grade people (sub t hit) op (marks t hit) (by omega)

theorem via_funds {i : Cover.Input} (v : Cover.Valid i q)
    (people : Persons q l r) (rates : Rates f i q r)
    (base : finalCost (sheet f) q l ≤ bound)
    (funds : Funds f q r prepaid bound) : passes f i prepaid bound := by
  apply pass v people rates _ (from_funds v funds)
  rw [sheet_sum people]; exact base

def captureFee (cs : Option Bool) (q : Pos) (l : Labels) (st : GState) (row : Raw) :=
  2*(9-st.losses) + getF row 17 - (Victim.result cs q l (getF row 17)).base - st.d

def atEnd (q : Pos) (st : GState) (sub : List Sq) :=
  Cover.input (q.royal white) st sub

theorem capture_cover {row : Raw} (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2≤ms.length)
    (limit : ms.length ≤ n) (h : ThroughPlans q l cs st sub) (pr : Printed n st sub cs q l row)
    (people : Persons q l r)
    (rates : Rates f (atEnd q st sub) q r) (first : f.opening=2)
    (tr : Victim.Triangle (Victim.surface cs q l (getF row 17)) (sheet f)) :
    passes f (atEnd q st sub) (decide (0<st.d)) (captureFee cs q l st row) := by
  have money := Victim.weighted size pl len limit h pr tr
  have base : finalCost (sheet f) q l ≤ captureFee cs q l st row := by
    unfold captureFee finalCost alive
    omega
  apply via_funds (Cover.atCall h) people rates base (credit people base ?_)
  intro chosen _ dies k _ neg low
  have funded := Victim.reserve size pl len limit h pr tr dies low
  simp only [decide_eq_false_iff_not] at neg
  unfold captureFee
  omega

#print axioms capture_cover
end
end Chess.Post
