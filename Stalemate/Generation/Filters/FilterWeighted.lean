import Stalemate.Generation.Filters.FilterOpen
namespace Chess.Post
open Ledger Endpoint Generator Generator.Cpp Cpp Kind Reconstruct
noncomputable section

variable {strong : Bool} {price : Victim.Metric} {q : Pos} {l r : Labels} {ms : List Move}
  {cs : Option Bool} {n : Nat} {st : GState} {sub : List Sq} {f : Metric}
  {w : Int} {chosen : Mask} [DecidablePred chosen] {k : Nat}

theorem home_reserve (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2≤ms.length)
    (limit : ms.length ≤ n) (h : ThroughPlans q l cs st sub)
    (tr : Edges strong (discount cs (actual q l)) price)
    (room : (n/2:Nat) ≤ mass 5 .labor q.board l + w)
    (none : st.d=0)
    (men : ∀ t, chosen t → alive q t)
    (cheap : ∀ t, chosen t → Victim.Opener (l t).origin →
      price t (Cover.colourAt q t) (l t).origin ≤ k) :
    Cover.sumAt chosen (fun t => (price t (Cover.colourAt q t) (l t).origin:Int)) +
      (scale strong-k) ≤ levy strong st (drops true (signature q l)) w := by
  have first : startAt n=start ∨ startAt n=darkStart := by
    rcases size with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  have path := home_path pl (by omega) h
  have budget := opened tr k first pl.trace h.actual.mate.whiteTurn len path
  have fin : Cover.sumAt chosen (fun t => (price t (Cover.colourAt q t) (l t).origin:Int)) ≤
      purse (Victim.capped price k) q l := Victim.cap_at_end men cheap
  have initial := blank (lower_cap tr k) n
  have init : mixed (Victim.capped price k) (startAt n) birth ≤ -16 := by
    change purse (Victim.capped price k) (startAt n) birth +
      mass 5 .labor start.board birth + mass 5 .losses start.board birth ≤ _
    rw [initial_mass 5 (by decide),initial_mass 5 (by decide)]
    simp only [Ledger.initial];omega
  obtain ⟨base,both⟩ := budget
  rw [mixed,loss_sum] at both
  have miss := h.loss
  rw [no_extra h none]
  cases strong <;> simp [scale,levy,none] at base both ⊢ <;> omega

theorem home_cover (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2≤ms.length)
    (limit : ms.length ≤ n) (h : ThroughPlans q l cs st sub)
    (people : Persons q l r) (rates : Rates f (atEnd q st sub) q r)
    (first : (f.opening:Int)=scale strong)
    (tr : Edges strong (discount cs (actual q l)) (sheet f))
    (room : (n/2:Nat) ≤ mass 5 .labor q.board l + w) :
    passes f (atEnd q st sub) (decide (0<st.d))
      (levy strong st (drops true (signature q l)) w) := by
  have base := budget_bound size pl limit h tr room
  apply via_funds (Cover.atCall h) people rates base (credit people base ?_)
  intro chosen _ men k _ neg cheap
  simp only [decide_eq_false_iff_not] at neg
  rw [first]
  exact home_reserve size pl len limit h tr room (by omega) men cheap

/-- A compact certificate for the local distance-table conditions. -/
structure Static (mode : Bool) (f : Metric) (cs : Option Bool) (q : Pos) (l : Labels)
    (i : Cover.Input) : Prop where
  normalized : (f.opening:Int)=scale mode
  costs : Edges mode (discount cs (actual q l)) (sheet f)
  rates : ∀ r, Persons q l r → Rates f i q r

structure Capture (f : Metric) (cs : Option Bool) (q : Pos) (l : Labels)
    (i : Cover.Input) (row : Raw) : Prop where
  normalized : f.opening=2
  costs : Victim.Triangle (Victim.surface cs q l (getF row 17)) (sheet f)
  rates : ∀ r, Persons q l r → Rates f i q r

structure FourTests (strong light capture : Metric) (q : Pos) (l : Labels)
    (cs : Option Bool) (st : GState) (sub : List Sq) (row : Raw) : Prop where
  first : passes strong (atEnd q st sub) (decide (0<st.d))
    (levy true st (drops true (signature q l)) ((st.w:Int) - getF row 22))
  adjusted : passes strong (atEnd q st sub) (decide (0<st.d))
    (levy true st (drops true (signature q l)) (getF row 17 - getF row 22))
  lightTest : passes light (atEnd q st sub) (decide (0<st.d))
    (levy false st (drops true (signature q l)) (getF row 17 - getF row 22))
  captureTest : passes capture (atEnd q st sub) (decide (0<st.d))
    (captureFee cs q l st row)

theorem four {row : Raw} {s a c : Metric} (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2≤ms.length)
    (limit : ms.length ≤ n) (h : ThroughPlans q l cs st sub) (pr : Printed n st sub cs q l row)
    (heavy : Static true s cs q l (atEnd q st sub))
    (light : Static false a cs q l (atEnd q st sub))
    (captures : Capture c cs q l (atEnd q st sub) row) :
    FourTests s a c q l cs st sub row := by
  have first : startAt n=start ∨ startAt n=darkStart := by
    rcases size with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  obtain ⟨people,ok⟩ := persons_of_trace pl.trace first (by omega)
  have spent := pr.detour
  have whiteTime := h.white
  have spare := pr.spare
  have strong (w : Int) := home_cover (w:=w) size pl len limit h ok (heavy.rates _ ok)
    heavy.normalized heavy.costs
  exact ⟨strong _ (by omega),strong _ (by omega),
    home_cover size pl len limit h ok (light.rates _ ok) light.normalized light.costs (by omega),
    capture_cover size pl len limit h pr ok (captures.rates _ ok) captures.normalized captures.costs⟩

#print axioms four
end
end Chess.Post
