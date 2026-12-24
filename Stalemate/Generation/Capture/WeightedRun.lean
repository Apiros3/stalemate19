import Stalemate.Generation.Capture.WeightedOffers

/-! Recursive weighted cover solver. A mandatory bid is paid net of the
    claim on its compulsory blocker. At the first uncovered escape only
    bidders hitting that square can be selected. Minimum fees are optional
    pruning, since Route has already justified paying the full net fee. -/
namespace Chess.Post.Check
open Ledger Kind Cpp Generator.Cpp Generator.Cpp.Cover
open scoped Chess.Generator.Scan.Geo Chess.Generator.Scan

structure State where
  left : Sq → Bool
  used : List Tag
  opening : Nat

def beginAt (row : Raw) (f : Metric) (paid : Bool) : State :=
  ⟨fun t => decide ((Match.input row).escape t),[],if paid then f.opening else 0⟩

def State.add (s : State) (g : Offer) : State :=
  ⟨fun t => s.left t && !g.hits t,s.used ++ g.men,max s.opening g.level⟩

def State.pays (s : State) (g : Offer) (b : Int) : Bool :=
  decide (0≤g.fee ∧ g.fee≤b ∧ ∀ a∈g.men, a∉s.used)

def State.enough (s : State) (f : Metric) (b : Int) :=
  decide (0≤b ∧ (f.opening:Int)-s.opening ≤ b)

def State.first (s : State) := Branch.bitOrder.find? s.left
def State.size (s : State) := (Branch.bitOrder.filter s.left).length

structure Same (s : State) (m : Mask) (u : Flags) : Prop where
  left : ∀ t, s.left t=true ↔ m t
  men : ∀ a, a∈s.used ↔ u.men a
  level : ∀ k, s.opening ≤ k ↔ ∀ n, u.level n → n ≤ k

variable {row : Raw} {f : Metric} {paid : Bool} {m : Mask} {u : Flags}
  {s : State} {g : Offer} {x : Bid} {b cap : Int} {js : List Job} {a : Sq}

theorem begins (row : Raw) (f : Metric) (paid : Bool) :
    Same (beginAt row f paid) (Match.input row).escape (.initial paid f.opening) := by
  constructor
  · intro t
    exact decide_eq_true_iff
  · simp [beginAt,Flags.initial]
  · intro k
    cases paid <;> simp [beginAt,Flags.initial]

theorem Same.add (h : Same s m u) (link : Linked g x) :
    Same (s.add g) (removes m x.hits) (u.plus x.flags) := by
  obtain ⟨men,level,hits,_⟩ := link
  constructor
  · intro t
    simp only [State.add,removes,Bool.and_eq_true,h.left,Bool.not_eq_true',← hits]
    simp
  · intro t
    simp only [State.add,Flags.plus,List.mem_append,h.men,men]
  · intro k
    simp only [State.add,Flags.plus,Nat.max_le,h.level,level]
    constructor
    · rintro ⟨a,c⟩ n (l|r)
      · exact a n l
      · exact c n r
    · exact fun hk => ⟨fun n e => hk n (.inl e),fun n e => hk n (.inr e)⟩

theorem Same.pays (h : Same s m u) (link : Linked g x)
    (fresh : u.fresh x.flags) (low : 0≤x.fee) (fits : x.fee≤b) : s.pays g b=true := by
  apply decide_eq_true
  rw [link.2.2.2]
  exact ⟨low,fits,fun a mem used => fresh _ ((h.men a).mp used) ((link.1 a).mp mem)⟩

theorem Same.first [DecidablePred m] (h : Same s m u) : s.first=firstBit m := by
  unfold State.first firstBit
  congr 1
  funext t
  exact Bool.eq_iff_iff.mpr ((h.left _).trans decide_eq_true_iff.symm)

theorem Same.done (h : Same s m u) (clear : ∀ t, ¬m t) (ask : u.ask f.opening b) :
    s.first=none ∧ s.enough f b=true :=
  ⟨List.find?_eq_none.mpr (fun t _ e => clear t ((h.left _).mp e)),
   decide_eq_true ⟨ask.1,ask.2 _ ((h.level _).mp (Nat.le_refl _))⟩⟩

theorem decreases (pick : s.first=some a) (hit : g.hits a=true) :
    (s.add g).size < s.size := by
  have mem : a ∈ Branch.bitOrder.filter s.left :=
    List.mem_filter.mpr ⟨List.mem_of_find?_eq_some pick,List.find?_some pick⟩
  have less : ((Branch.bitOrder.filter s.left).filter (fun t => !g.hits t)).length <
      (Branch.bitOrder.filter s.left).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨a,mem,by simp [hit]⟩
  simp only [List.filter_filter] at less
  simpa only [State.size,State.add,Bool.and_comm] using less

def finish (row : Raw) (f : Metric) : Nat → State → Int → Bool
  | 0,s,b => s.first.isNone && s.enough f b
  | n+1,s,b =>
    match s.first with
    | none => s.enough f b
    | some a => (extras row f).any fun g =>
      g.hits a && s.pays g b && finish row f n (s.add g) (b-g.fee)

theorem finish_ok (h : Finish f (Match.input row) cap m u b) (v : Same s m u)
    {n : Nat} (fuel : s.size ≤ n) : finish row f n s b=true := by
  induction h generalizing s n with
  | done clear ask =>
    obtain ⟨none,paid⟩ := v.done (f:=f) clear ask
    cases n <;> simp [finish,none,paid]
  | @next m u b t x pick _ off _ hit ok lo fits _ ih =>
    obtain ⟨g,mem,link⟩ := extra_hit off
    obtain ⟨d,pick⟩ := pick
    letI := d
    have first := v.first.trans pick
    have live := (link.2.2.1 _).mpr hit
    have dec := decreases first live
    cases n with
    | zero => omega
    | succ n =>
      rw [finish,first]
      exact List.any_eq_true.mpr ⟨g,mem,Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨live,v.pays link ok lo fits⟩,
          by rw [link.2.2.2]; exact ih (v.add link) (by omega)⟩⟩

def search (row : Raw) (f : Metric) : List Job → State → Int → Bool
  | [],s,b => finish row f s.size s b
  | j::js,s,b => (required row f j).any fun g =>
      s.pays g b && search row f js (s.add g) (b-g.fee)

theorem search_ok (h : Route f (Match.input row) js m u b) (v : Same s m u) :
    search row f js s b=true := by
  induction h generalizing s with
  | @finish m _ _ _ tail =>
    letI : DecidablePred m := fun t => decidable_of_iff (s.left t=true) (v.left t)
    exact finish_ok (tail m (fun _ yes => yes)) v (Nat.le_refl _)
  | step offered ok nonneg cheap _ ih =>
    obtain ⟨g,mem,link⟩ := required_hit offered
    rw [search]
    exact List.any_eq_true.mpr ⟨g,mem,Bool.and_eq_true_iff.mpr
      ⟨v.pays link ok nonneg cheap,by rw [link.2.2.2]; exact ih (v.add link)⟩⟩

def run (row : Raw) (f : Metric) (prepaid : Bool) (budget : Int) : Bool :=
  let net := budget - Ledger.total (debit row f)
  decide (0≤net) && search row f (Generator.Scan.Geo.jobs row) (beginAt row f prepaid) net

theorem passes_ok (h : passes f (Match.input row) paid b) : run row f paid b=true := by
  simp only [run,debit_eq,Generator.Scan.Geo.jobs_eq]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.1,search_ok h.2.1 (begins _ _ _)⟩

#print axioms passes_ok
end Chess.Post.Check
