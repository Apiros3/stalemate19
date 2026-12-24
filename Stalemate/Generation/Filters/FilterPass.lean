import Stalemate.Generation.Filters.FilterRoute
namespace Chess.Post
open Kind Ledger Endpoint Generator.Cpp Generator.Cpp.Cover
noncomputable section

variable {f : Metric} {q : Pos} {l r : Labels} {i : Input}
    {prepaid : Bool} {budget : Int} {gs hs : List Rack} {left : Int}

def afterClaims (f : Metric) (i : Input) (budget : Int) :=
  budget - total (f.advance i)

def passes (f : Metric) (i : Input) (prepaid : Bool) (budget : Int) :=
  let b := afterClaims f i budget
  0≤b ∧ Route f i (jobs i) i.escape (Flags.initial prepaid f.opening) b ∧
    ∀ gs hs left, Build f i (jobs i) b gs left → gs.Perm hs →
      Nonnegative b gs ∧ 0≤left ∧ Select f i left hs i.escape
        (Flags.initial prepaid f.opening) left

theorem claim_debit (v : Cover.Valid i q) (p : Mask) [DecidablePred p]
    (h : ∀ a, p a → alive q a) :
    sumAt p (due f i q r) + total (f.advance i) ≤ sumAt (alive q) (Fare f q r) +
      sumAt (removes (alive q) p) (fun a => f.advance i a - Fare f q r a) := by
  unfold sumAt; rw [add_total,add_total]
  apply mono_total
  intro a ha
  by_cases selected : p a
  · have live := h a selected
    simp [selected,live,due,Metric.net,removes,Fare]
  by_cases live : alive q a
  · simp [selected,live,removes]; omega
  have no : ¬i.caps a := fun yes => live ⟨ha,(v.caps a yes).2.2⟩
  simp [selected,live,removes,Metric.advance,no]

theorem total_claims (v : Cover.Valid i q) :
    sumAt (alive q) (due f i q r) + total (f.advance i) =
      sumAt (alive q) (Fare f q r) := by
  unfold sumAt
  rw [add_total]
  unfold total; congr 1
  apply List.map_congr_left
  intro a ha
  by_cases live : alive q a
  · simp [live,due,Metric.net,Fare]
  have no : ¬i.caps a := fun yes => live ⟨ha,(v.caps a yes).2.2⟩
  simp [live,Metric.advance,no]

/-- Opening reserve is kept for selected jobs even if an actual opener
    does not appear in this subcover. In that case the unselected opener
    can pay for the reserve from its own price. -/
theorem funds_of_credit
    (base : sumAt (alive q) (Fare f q r) ≤ budget)
    (credit : prepaid=true ∨ sumAt (alive q) (Fare f q r) + f.opening ≤ budget ∨
      ∃ a, alive q a ∧ (f.grade a (colourAt q a) (man q r a):Int) ≤ Fare f q r a ∧
        sumAt (alive q) (Fare f q r) + f.opening -
          f.grade a (colourAt q a) (man q r a) ≤ budget) :
    Funds f q r prepaid budget := by
  intro p _ sub k paid grade
  have split := sum_sub sub (Fare f q r)
  have lower : 0 ≤ sumAt (removes (alive q) p) (Fare f q r) := by
    apply nonneg_total; intro a _; unfold Fare; split <;> omega
  rcases credit with pre|fee|⟨a,live,enabled,available⟩
  · have openCost := paid pre
    omega
  · omega
  by_cases chosen : p a
  · have enough := grade _ chosen
    omega
  have unused : removes (alive q) p a := ⟨live,chosen⟩
  have price : Fare f q r a ≤ sumAt (removes (alive q) p) (Fare f q r) := by
    let one : Mask := fun t => t=a
    have eq : sumAt one (Fare f q r) = Fare f q r a := by
      have h := replace_sum (f:=fun _ => (0:Int))
        (g:=fun t : Sq => if one t then Fare f q r t else 0)
        squares_once live.1 (by intro _ ne; simp [one,ne])
      have zero : (squares.map (fun _ => (0:Int))).sum=0 := zero_sum
      simpa [sumAt,total,one,zero] using h
    have small := sum_sub (avail:=removes (alive q) p) (part:=one)
      (by intro x eq; change x=a at eq; subst x; exact unused) (Fare f q r)
    have other : 0 ≤ sumAt (removes (removes (alive q) p) one) (Fare f q r) := by
      apply nonneg_total; intro a _; unfold Fare; split <;> omega
    omega
  omega

/-- At the end of the mandatory phase all blocker credits were reclaimed.
    At earlier stages the unpaid-opening condition is only needed for
    subsets containing all still-mandatory blockers. -/
def Reserve (f : Metric) (i : Input) (q : Pos) (r : Labels)
    (prepaid : Bool) (budget : Int) :=
  ∀ (p : Mask) [DecidablePred p], (∀ a, p a → alive q a) →
    (∀ a, alive q a → i.caps a → p a) →
    ∀ k : Nat, (prepaid=true → f.opening ≤ k) →
      (∀ a, p a → f.grade a (colourAt q a) (man q r a) ≤ k) →
      sumAt p (due f i q r) + ((f.opening:Int)-k) ≤ afterClaims f i budget

theorem from_funds (v : Cover.Valid i q)
    (funded : Funds f q r prepaid budget) : Reserve f i q r prepaid budget := by
  intro p _ sub blocks k pre grades
  have bound := funded p sub k pre grades
  have eq : sumAt p (due f i q r) + total (f.advance i) = sumAt p (Fare f q r) := by
    unfold sumAt; rw [add_total]; unfold total; congr 1
    apply List.map_congr_left
    intro a _
    by_cases selected : p a
    · simp [selected,due,Metric.net,Fare]
    have no : ¬i.caps a := fun c => selected (blocks a ⟨(v.caps a c).1,(v.caps a c).2.2⟩ c)
    simp [selected,Metric.advance,no]
  unfold afterClaims
  omega

theorem pass (v : Cover.Valid i q) (persons : Persons q l r)
    (rates : Rates f i q r)
    (money : sumAt (alive q) (Fare f q r) ≤ budget)
    (reserve : Reserve f i q r prepaid budget) :
    passes f i prepaid budget := by
  have balance := total_claims (f:=f) (r:=r) v
  let flags := Flags.initial prepaid f.opening
  have ready : Back f i q r (jobs i) (alive q) i.escape flags
      (afterClaims f i budget) := by
    refine ⟨by unfold afterClaims; omega,?_,fun _ h => h,?_,fun _ h => h,
      by intro a h t; exact t,fun _ _ _ on e _ => ⟨on,e⟩,fun _ _ h => v.allCaps h⟩
    · intro sub _ small blocks k h
      exact reserve sub small blocks k (fun p => h _ ⟨p,rfl⟩)
    · rintro t ⟨on,ne,adj,no⟩
      rw [v.king] at ne adj
      obtain ⟨a,ha,z,_,_,here,_,hit⟩ := v.terminal.mob_source on ne adj
        (fun e => no ((v.friends _ on).mpr e))
      exact ⟨a,⟨ha,z,here⟩,by simpa [colourAt,here,Input.attack] using hit _ v.thinner⟩
  have route := ready.solve v persons rates (List.Sublist.refl _)
  exact ⟨ready.positive rates,route,fun _ _ _ => route.compiled⟩

#print axioms pass
end
end Chess.Post
