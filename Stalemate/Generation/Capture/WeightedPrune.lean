import Stalemate.Generation.Capture.WeightedRun

/-! Reserve the minimum net charge for every remaining group before
    selecting mandatory men. Sort by the number of surviving bids.
    `Build` establishes that this pruning never loses the last witness. -/
namespace Chess.Post.Check
open Ledger Kind Cpp Generator.Cpp Generator.Cpp.Cover
open scoped Chess.Generator.Scan.Geo Chess.Generator.Scan

structure Group where
  offers : List Offer
  floor : Int

def Group.rack (g : Group) : Rack :=
  ⟨fun x => ∃ a ∈ g.offers, Linked a x,g.floor⟩

def cheapest : List Offer → Int
  | [] => 100
  | x::xs => min x.fee (cheapest xs)

theorem cheap_le {a : Offer} {xs : List Offer} (m : a ∈ xs) : cheapest xs ≤ a.fee := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [cheapest]
    rcases List.mem_cons.mp m with rfl|mem
    · exact Int.min_le_left _ _
    · exact Int.le_trans (Int.min_le_right _ _) (ih mem)

def group (row : Raw) (f : Metric) (j : Job) (b : Int) :=
  let ys := (required row f j).filter (fun a => decide (a.fee≤b))
  (⟨ys,cheapest ys⟩ : Group)

theorem prepared (row : Raw) (f : Metric) (j : Job) (b : Int) :
    Prepared f (Match.input row) j b (group row f j b).rack := by
  constructor
  · intro x raw hit
    obtain ⟨g,m,link⟩ := required_hit raw
    have low : g.fee≤b := by rw [link.2.2.2]; exact hit
    exact ⟨x,⟨g,List.mem_filter.mpr ⟨m,decide_eq_true low⟩,link⟩,.refl _⟩
  · rintro x ⟨g,m,link⟩
    rw [←link.2.2.2]
    exact cheap_le m

def build (row : Raw) (f : Metric) : List Job → Int → List Group × Int
  | [],b => ([],b)
  | j::js,b =>
    let g := group row f j b
    let rest := build row f js (b-g.floor)
    (g::rest.1,rest.2)

theorem built (row : Raw) (f : Metric) (js : List Job) (b : Int) :
    Build f (Match.input row) js b ((build row f js b).1.map Group.rack)
      (build row f js b).2 := by
  induction js generalizing b with
  | nil => exact .done _
  | cons j js ih =>
    simp only [build,List.map_cons]
    exact .add (prepared ..) (ih _)

def optional (opts : List Offer) (f : Metric) : Nat → State → Int → Bool
  | 0,s,b => s.first.isNone && s.enough f b
  | n+1,s,b =>
    match s.first with
    | none => s.enough f b
    | some a => opts.any fun g =>
      g.hits a && s.pays g b && optional opts f n (s.add g) (b-g.fee)

theorem optional_eq (row : Raw) (f : Metric) (n : Nat) (s : State) (b : Int) :
    optional (extras row f) f n s b=finish row f n s b := by
  induction n generalizing s b with
  | zero => rfl
  | succ n ih => simp only [optional,finish,ih]; rfl

def admits (s : State) (g : Offer) (b : Int) :=
  decide (g.fee≤b ∧ ∀ a∈g.men, a∉s.used)

def choose (opts : List Offer) (f : Metric) : List Group → State → Int → Bool
  | [],s,b => optional opts f s.size s b
  | g::gs,s,b =>
    let cap := b+g.floor
    g.offers.any fun a => admits s a cap && choose opts f gs (s.add a) (cap-a.fee)

variable {row : Raw} {f : Metric} {paid : Bool} {m : Mask} {u : Flags}
  {s : State} {g : Offer} {x : Bid} {b cap : Int} {gs : List Group}

theorem choose_ok (h : Select f (Match.input row) cap (gs.map Group.rack) m u b)
    (v : Same s m u) :
    choose (extras row f) f gs s b=true := by
  induction gs generalizing m u b s with
  | nil =>
    cases h with
    | finish tail =>
      rw [choose,optional_eq]
      exact finish_ok tail v (Nat.le_refl _)
  | cons g gs ih =>
    cases h with
    | @step _ _ _ _ _ y offered ok _ fits tail =>
      obtain ⟨a,mem,link⟩ := offered
      have okFee : admits s a (b+g.floor)=true := by
        apply decide_eq_true
        rw [link.2.2.2]
        exact ⟨fits,fun t hm used => ok _ ((v.men _).mp used) ((link.1 _).mp hm)⟩
      rw [choose]
      exact List.any_eq_true.mpr ⟨a,mem,Bool.and_eq_true_iff.mpr
        ⟨okFee,by rw [link.2.2.2]; exact ih tail (v.add link)⟩⟩

def sorted (gs : List Group) :=
  gs.mergeSort (fun a c => decide (a.offers.length ≤ c.offers.length))

theorem sorted_perm (gs : List Group) :
    (gs.map Group.rack).Perm ((sorted gs).map Group.rack) :=
  (List.mergeSort_perm gs _).symm.map Group.rack

def pruned (row : Raw) (f : Metric) (prepaid : Bool) (budget : Int) : Bool :=
  let net := budget - Ledger.total (debit row f)
  if 0 ≤ net then
    let layout := build row f (Generator.Scan.Geo.jobs row) net
    if 0 ≤ layout.2 then
      choose (extras row f) f (sorted layout.1) (beginAt row f prepaid) layout.2
    else false
  else false

theorem pruned_ok (h : passes f (Match.input row) paid b) :
    pruned row f paid b=true := by
  simp only [pruned,debit_eq,Generator.Scan.Geo.jobs_eq]
  let net := afterClaims f (Match.input row) b
  obtain ⟨_,nonneg,select⟩ := h.2.2 _ _ _ (built row f _ net) (sorted_perm _)
  change (if 0 ≤ net then (if 0 ≤ (build row f (jobs (Match.input row)) net).2 then _ else _) else _) = true
  rw [if_pos h.1,if_pos nonneg]
  exact choose_ok select (begins _ _ _)

#print axioms pruned_ok
end Chess.Post.Check
