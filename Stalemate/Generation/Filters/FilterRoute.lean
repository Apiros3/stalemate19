import Stalemate.Generation.Filters.FilterOrder
namespace Chess.Post
open Kind Ledger Endpoint Generator.Cpp Generator.Cpp.Cover
noncomputable section

variable {f : Metric} {q : Pos} {l r : Labels} {i : Input}
    {u : Flags} {avail m part : Mask} {b : Int} {js : List Job}

def due (f : Metric) (i : Input) (q : Pos) (r : Labels) (a : Sq) :=
  f.net i a (colourAt q a) (man q r a)

def actualBid (f : Metric) (i : Input) (q : Pos) (r : Labels) (p : Mask) [DecidablePred p]
    (bound : ∀ a, p a → a ∈ squares) :=
  f.emit i p (colourAt q) (man q r) bound

structure Rates (f : Metric) (i : Input) (q : Pos) (r : Labels) : Prop where
  lower : ∀ a, alive q a → 0 ≤ due f i q r a
  cheap : ∀ a, alive q a → i.free a → f.low a ≤ f.cost a (colourAt q a) (man q r a)
  promo : ∀ a, alive q a → man q r a=none → f.promo ≤ f.cost a (colourAt q a) (man q r a)

def Fare (f : Metric) (q : Pos) (r : Labels) (a : Sq) : Int :=
  f.cost a (colourAt q a) (man q r a)

/-- For every subset of survivors, reserve the unpaid part of Black's
    opening if this subset did not already pay for it. -/
def Funds (f : Metric) (q : Pos) (r : Labels) (prepaid : Bool) (budget : Int) :=
  ∀ (p : Mask) [DecidablePred p], (∀ a, p a → alive q a) →
    ∀ k : Nat, (prepaid=true → f.opening ≤ k) →
      (∀ a, p a → f.grade a (colourAt q a) (man q r a) ≤ k) →
      sumAt p (Fare f q r) + max 0 ((f.opening:Int)-k) ≤ budget

structure Back (f : Metric) (i : Input) (q : Pos) (r : Labels)
    (js : List Job) (avail m : Mask) [DecidablePred avail] (u : Flags) (b : Int) : Prop where
  cash : sumAt avail (due f i q r) ≤ b
  unpaid : ∀ (sub : Mask) [DecidablePred sub], (∀ a, sub a → avail a) →
    (∀ a, avail a → i.caps a → sub a) →
    ∀ k : Nat, (∀ n, u.level n → n≤k) →
      (∀ a, sub a → f.grade a (colourAt q a) (man q r a) ≤ k) →
      sumAt sub (due f i q r) + ((f.opening:Int)-k) ≤ b
  relevant : ∀ t, m t → i.escape t
  defended : ∀ t, m t → ∃ a, avail a ∧ i.attack a (colourAt q a) t
  available : ∀ a, avail a → alive q a
  unused : ∀ a, avail a → ¬u.men (man q r a)
  intact : ∀ j ∈ js, ∀ a ∈ squares, Enemy q a → j.foot i a → avail a
  left : ∀ a, avail a → i.caps a → ∃ j ∈ js, j.foot i a

variable [DecidablePred avail] [DecidablePred part]

theorem zero_sum : total (fun _ => 0)=0 := by decide +kernel

theorem Back.positive (bk : Back f i q r js avail m u b) (rates : Rates f i q r) :
    0 ≤ b := by
  apply Int.le_trans _ bk.cash
  apply nonneg_total
  intro a _
  split
  · next e => exact rates.lower a (bk.available a e)
  · exact Int.le_refl _

theorem Back.finish (bk : Back f i q r [] avail m u b) (rates : Rates f i q r) :
    u.ask f.opening b := by
  refine ⟨bk.positive rates,?_⟩
  intro k lo
  have p := bk.unpaid (fun _ => False) (by simp)
    (by intro a ha cap; obtain ⟨_,e,_⟩ := bk.left a ha cap; contradiction) k lo (by simp)
  simpa [sumAt,zero_sum] using p

theorem Back.restrict (bk : Back f i q r js avail m u b)
    {n : Mask} (sub : ∀ t, n t → m t) : Back f i q r js avail n u b :=
  {bk with relevant:=fun _ h => bk.relevant _ (sub _ h),
           defended:=fun _ h => bk.defended _ (sub _ h)}

theorem sum_sub (inc : ∀ a, part a → avail a) (price : Sq → Int) :
    sumAt avail price = sumAt part price + sumAt (removes avail part) price := by
  unfold sumAt; rw [add_total]; congr 1; funext a
  by_cases chosen : part a
  · simp [removes,chosen,inc a chosen]
  · simp [removes,chosen]

theorem Back.choose (bk : Back f i q r js avail m u b)
    (v : Cover.Valid i q) (persons : Persons q l r) (rates : Rates f i q r)
    (inc : ∀ a, part a → avail a)
    {rest : List Job}
    (intact : ∀ j ∈ rest, ∀ a ∈ squares, Enemy q a → j.foot i a → removes avail part a)
    (left : ∀ a, removes avail part a → i.caps a → ∃ j ∈ rest, j.foot i a) :
    let x := actualBid f i q r part (fun a h => (bk.available _ (inc a h)).1)
    truthful f i part (colourAt q) (man q r) ∧
    u.fresh x.flags ∧ 0≤x.fee ∧ x.fee ≤ b ∧
    Back f i q r rest (removes avail part) (removes m x.hits)
      (u.plus x.flags) (b-x.fee) := by
  intro x
  have each (a : Sq) (ha : part a) := bk.available a (inc a ha)
  have truth : truthful f i part (colourAt q) (man q r) := by
    refine ⟨?_,fun a b ha hb => persons.unique (each _ ha) (each _ hb)⟩
    intro a ha
    have yes := each a ha
    refine ⟨yes.1,persons.genuine yes,?_,rates.promo a yes⟩
    obtain ⟨on,z,here⟩ := yes
    simp only [colourAt,here,Option.getD_some,v.king]; exact v.terminal.no_check on here
  have price : x.fee=sumAt part (due f i q r) := rfl
  have pos {p : Mask} [DecidablePred p] (sub : ∀ a, p a → avail a) : 0 ≤ sumAt p (due f i q r) := by
    apply nonneg_total; intro a _
    split
    · next h => exact rates.lower a (bk.available a (sub a h))
    · exact Int.le_refl _
  have money := bk.cash
  rw [sum_sub inc,←price] at money
  have nn := pos (p:=removes avail part) (fun _ h => h.1)
  refine ⟨truth,?_,price.symm ▸ pos inc,by omega,by omega,?_,fun _ h => bk.relevant _ h.1,?_,
    fun _ h => bk.available _ h.1,?_,intact,left⟩
  · rintro t hit ⟨a,ha,rfl⟩
    exact bk.unused a (inc a ha) hit
  · intro sub _ small blocks k old new
    let p : Mask := fun a => part a ∨ sub a
    have h := bk.unpaid p (fun a h => h.elim (inc a) (fun e => (small a e).1)) (by
        intro a ha cap
        by_cases e : part a
        · exact .inl e
        · exact .inr (blocks a ⟨ha,e⟩ cap)) k
      (fun _ y => old _ (.inl y)) (by
        rintro a (s|s)
        · exact old _ (.inr ⟨a,s,rfl⟩)
        · exact new a s)
    have cut : removes p part = sub := by
      funext a; apply propext
      exact ⟨fun e => e.1.resolve_left e.2,fun e => ⟨.inr e,(small a e).2⟩⟩
    have cost : sumAt (removes p part) (due f i q r) = sumAt sub (due f i q r) := by
      simp only [sumAt,cut]
    rw [sum_sub (part:=part) (avail:=p) (fun _ h => .inl h),cost,←price] at h
    omega
  · intro t ht
    obtain ⟨a,aa,hit⟩ := bk.defended _ ht.1
    exact ⟨a,⟨aa,fun e => ht.2 ⟨a,e,bk.relevant _ ht.1,hit⟩⟩,hit⟩
  · rintro a ha (earlier|⟨t,ht,eq⟩)
    · exact bk.unused a ha.1 earlier
    · have ne := persons.unique (each t ht) (bk.available a ha.1) eq
      exact ha.2 (ne ▸ ht)

theorem Back.extras [DecidablePred m] (bk : Back f i q r [] avail m u b) (v : Cover.Valid i q)
    (persons : Persons q l r) (rates : Rates f i q r) :
    Finish f i b m u b := by
  suffices gen : ∀ k : Nat, count avail ≤ k → Finish f i b m u b from
    gen (count avail).toNat (by omega)
  intro k
  induction k generalizing avail m u b with
  | zero =>
    intro bound
    refine .done ?_ (bk.finish rates)
    intro t ht
    obtain ⟨a,ha,_⟩ := bk.defended _ ht
    have one := Branch.positive (p:=avail) (bk.available _ ha).1 ha
    omega
  | succ k ih =>
    intro bound
    cases e : firstBit m with
    | none =>
      refine .done ?_ (bk.finish rates)
      intro t ht
      exact List.find?_eq_none.mp e t ((bitEq _).mpr (bk.relevant _ ht).1) (decide_eq_true ht)
    | some t =>
      have ht : m t := of_decide_eq_true (List.find?_some (l:=Branch.bitOrder)
          (p:=fun u => decide (m u)) e)
      obtain ⟨a,ha,hit⟩ := bk.defended _ ht
      have real := bk.available _ ha
      obtain ⟨free,_,showing⟩ := v.enemy real.1 real.2
      have no : ¬i.caps a := by
        intro blocked; obtain ⟨_,gone,_⟩ := bk.left a ha blocked; contradiction
      obtain ⟨ht',ne,near,_⟩ := bk.relevant _ ht
      have raw : i.raw a := ⟨t,ht',ne,near,_,attacks_thinner hit (by intro _ _ _; rfl)⟩
      let part := fun u : Sq => u=a
      let next := removes avail part
      obtain ⟨truth,safe,nn,price,step⟩ := bk.choose (part:=part) (rest:=[]) v persons rates
        (by intro u h; change u=a at h; subst u; exact ha) (by simp)
        (fun _ x => bk.left _ x.1)
      have allowed : i.free a := ⟨free,no,showing,raw⟩
      have dec : count avail = count next + count part := by
        unfold count; rw [add_total]; congr 1; funext u
        by_cases eq : u=a
        · subst u; simp [next,removes,flag,part,ha]
        · simp [next,removes,flag,part,eq]
      have one : count part=1 := Generator.Cpp.singleton real.1
      have tail := ih step (by change count next ≤ _; omega)
      exact .next (x:=actualBid f i q r part (by intro x e; change x=a at e; subst x; exact real.1))
        ⟨_,e⟩ ht ⟨a,_,_,real.1,allowed,truth,rates.cheap _ real allowed,rfl⟩ price
        ⟨a,rfl,bk.relevant _ ht,hit⟩ safe nn price (tail.recap (Int.le_refl _) (by omega))

theorem select_option {j : Job} (v : Cover.Valid i q) (r : j.required i) :
    ∃ m, Nonempty (DecidablePred m) ∧ j.legal i (colourAt q) m ∧
      (∀ a, m a → j.foot i a ∧ a ∈ squares ∧ Enemy q a) ∧
      (∀ a, i.caps a → j.foot i a → m a) := by
  cases j with
  | pin t =>
    obtain ⟨_,_,a,pin⟩ := v.pins _ r
    obtain ⟨ray,z,here,align⟩ := v.source pin
    let m := fun u => u=a ∨ i.shared t u
    have yes : ∀ u, m u → i.ray t u ∧ u ∈ squares ∧ Enemy q u := by
      rintro u (rfl|h)
      · exact ⟨ray,pin.1,_,here⟩
      · exact ⟨h.1,h.1.1.1,(v.caps _ h.2).2.2⟩
    exact ⟨m,⟨inferInstance⟩,⟨a,ray,by simpa [colourAt,here] using align,fun _ => Iff.rfl⟩,
      yes,fun _ cap ray => .inr ⟨ray,cap⟩⟩
  | single t =>
    have cap : i.caps t := (show i.single t from r).1
    obtain ⟨on,_,occupant⟩ := v.caps _ cap
    let m := fun u => u=t
    have yes : ∀ u, m u → u=t ∧ u ∈ squares ∧ Enemy q u := by
      intro u eq; change u=t at eq; subst u; exact ⟨rfl,on,occupant⟩
    exact ⟨m,⟨inferInstance⟩,(fun _ => Iff.rfl),yes,fun _ _ h => h⟩

theorem Back.solve (bk : Back f i q r js avail m u b) (v : Cover.Valid i q)
    (persons : Persons q l r) (rates : Rates f i q r)
    (remaining : js.Sublist (jobs i)) : Route f i js m u b := by
  induction js generalizing avail m u b with
  | nil =>
    exact .finish (bk.positive rates) (fun _ _ sub => (bk.restrict sub).extras v persons rates)
  | cons j js ih =>
    have required := (v.jobsRequired _).mp (remaining.subset List.mem_cons_self)
    have apart := (List.pairwise_cons.mp (v.separate.sublist remaining)).1
    obtain ⟨part,⟨d⟩,choice,all,paid⟩ := select_option v required
    have inc : ∀ a, part a → avail a := by
      intro a here
      obtain ⟨foot,on,enemy⟩ := all _ here
      exact bk.intact _ List.mem_cons_self _ on enemy foot
    obtain ⟨truth,safe,nn,price,step⟩ := bk.choose (rest:=js) v persons rates inc
      (fun k hk a on enemy foot => ⟨bk.intact k (List.mem_cons_of_mem _ hk) _ on enemy foot,
        fun e => apart k hk _ (all _ e).1 foot⟩) (by
        intro a h cap
        obtain ⟨k,mem,foot⟩ := bk.left _ h.1 cap
        rcases List.mem_cons.mp mem with e|tail
        · subst k; exact (h.2 (paid _ cap foot)).elim
        · exact ⟨k,tail,foot⟩)
    exact .step ⟨part,d,_,_,fun _ h => (all _ h).2.1,choice,truth,rfl⟩ safe nn price
      (ih step ((List.Sublist.cons j (List.Sublist.refl js)).trans remaining))

#print axioms Back.solve
end
end Chess.Post
