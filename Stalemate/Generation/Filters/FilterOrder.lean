import Stalemate.Generation.Filters.FilterGroups
namespace Chess.Post
open Ledger Generator.Cpp Generator.Cpp.Cover
noncomputable section

variable {f : Metric} {i : Input} {m : Mask} {u : Flags} {b c d cap : Int}
    {js : List Job} {gs hs : List Rack}

theorem Finish.recap (h : Finish f i cap m u b) (room : b≤c) (maxOk : c≤d) :
    Finish f i d m u c := by
  induction h generalizing c with
  | done done money =>
    exact .done done ⟨Int.le_trans money.1 room,
      fun k small => Int.le_trans (money.2 k small) room⟩
  | next pick hit ok _ live safe nn fits _ ih =>
    exact .next pick hit ok (by omega) live safe nn (by omega) (ih (by omega) (by omega))

private theorem inter (a s t : Mask) :
    removes (removes a s) t=removes (removes a t) s := by
  funext x; apply propext
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

/-- The insertion sort on group sizes merely permutes independent groups.
    Net charges above their exact minima are nonnegative. -/
theorem Select.reorder (perm : gs.Perm hs) (h : Select f i cap gs m u b) :
    Select f i cap hs m u b := by
  induction perm generalizing m u b with
  | nil => exact h
  | cons _ _ ih =>
    cases h with
    | step off ok nn fits tail => exact .step off ok nn fits (ih tail)
  | trans _ _ first second => exact second (first h)
  | swap x y xs =>
    cases h with
    | @step _ _ _ _ _ a ah ak an _ more =>
      cases more with
      | @step _ _ _ _ _ r rh rk rn fits rest =>
        have rp : u.fresh r.flags := fun t e => rk t (.inl e)
        have ap : (u.plus r.flags).fresh a.flags := by
          rintro t (e|e) bad
          · exact ak t e bad
          · exact rk t (.inr bad) e
        refine .step rh rp rn (by omega) (.step ah ap an (by omega) ?_)
        rw [inter,Flags.swap]
        rw [show b+x.floor-r.fee+y.floor-a.fee=b+y.floor-a.fee+x.floor-r.fee by omega]
        exact rest

/-- Raw selections have no minimum debits yet. They must work for every
    smaller set of escapes, covering the case of a dominating merge. -/
inductive Route (f : Metric) (i : Input) : List Job → Mask → Flags → Int → Prop where
  | finish {m : Mask} {u : Flags} {b : Int} (live : 0≤b)
      (tail : ∀ (n : Mask) [DecidablePred n], (∀ t, n t → m t) → Finish f i b n u b) :
      Route f i [] m u b
  | step {js : List Job} {j : Job} {m : Mask} {u : Flags} {b : Int} {x : Bid}
      (offered : raw f i j x) (ok : u.fresh x.flags)
      (nonneg : 0 ≤ x.fee) (cheap : x.fee ≤ b)
      (tail : Route f i js (removes m x.hits) (u.plus x.flags) (b-x.fee)) :
      Route f i (j::js) m u b

/-- A scan may encounter an empty group, whose sentinel price 100 can
    never pay for an actual option. The proof below rules out that case
    by locating an admitted choice at every stage. -/
inductive Build (f : Metric) (i : Input) : List Job → Int → List Rack → Int → Prop where
  | done (b : Int) : Build f i [] b [] b
  | add {g : Rack} {gs : List Rack} {b c : Int} {js : List Job} {j : Job}
      (step : Prepared f i j b g)
      (more : Build f i js (b-g.floor) gs c) :
      Build f i (j::js) b (g::gs) c

inductive Nonnegative : Int → List Rack → Prop where
  | nil {c : Int} (h : 0≤c) : Nonnegative c []
  | cons {b : Int} {g : Rack} {gs : List Rack} (h : 0≤b)
      (inhabited : ∃ x, g.bids x)
      (tail : Nonnegative (b-g.floor) gs) : Nonnegative b (g::gs)

private theorem Select.more (h : Select f i cap gs m u b) (room : b≤c) :
    Select f i cap gs m u c := by
  induction h generalizing c with
  | finish tail =>
    apply Select.finish
    clear gs
    induction tail generalizing c with
    | done done money =>
      exact .done done ⟨Int.le_trans money.1 room,
        fun k small => Int.le_trans (money.2 k small) room⟩
    | next pick hit ok vis live safe nn fits _ ih =>
      exact .next pick hit ok vis live safe nn (by omega) (ih (by omega))
  | step off ok nn fits _ ih => exact .step off ok nn (by omega) (ih (by omega))

theorem Route.reserve (h : Route f i js m u b)
    (layout : Build f i js d gs c) (room : b≤d) :
    Nonnegative d gs ∧ 0 ≤ c-(d-b) ∧
    ∀ (n : Mask) [DecidablePred n], (∀ t, n t → m t) → Select f i c gs n u (c-(d-b)) := by
  induction h generalizing gs d c with
  | @finish m u b live tail =>
    cases layout
    exact ⟨.nil (by omega),by omega,fun n _ sub =>
      .finish ((tail n sub).recap (by omega) (by omega))⟩
  | @step _ _ m u b x off ok nn fits _ ih =>
    cases layout with
    | @add g gs d c _ _ prep tail =>
      obtain ⟨y,hy,flags,cheap,contain⟩ := prep.keep x off (by omega)
      have low := prep.min y hy
      obtain ⟨positive,bound,sel⟩ := ih tail (by omega)
      refine ⟨.cons (by omega) ⟨y,hy⟩ positive,by omega,?_⟩
      intro n _ sub
      refine .step hy (by rw [flags];exact ok) low (by omega) ?_
      rw [flags]
      apply Select.more (sel (removes n y.hits) ?_) (by omega)
      exact fun t h => ⟨sub t h.1,fun a => h.2 (contain t a)⟩

theorem Route.compiled [DecidablePred m] (h : Route f i js m u b)
    (layout : Build f i js b gs c) (sort : gs.Perm hs) :
    Nonnegative b gs ∧ 0≤c ∧ Select f i c hs m u c := by
  obtain ⟨nonneg,paid,select⟩ := h.reserve layout (Int.le_refl b)
  simp only [Int.sub_self,Int.sub_zero] at paid select
  exact ⟨nonneg,paid,Select.reorder sort (select m fun _ h => h)⟩

#print axioms Route.compiled
end
end Chess.Post
