import WeightedPrune

/-! C++ finish() indexes the optional bids under every escape they
    can cover. Pay for a bid once, remove all its attacks and continue
    at the lowest uncovered escape. The budget filter uses the full
    residual at the root as in maxExtra. -/
namespace Chess.Post.Check.Index
open Ledger Kind Cpp Generator.Cpp Generator.Cpp.Cover
open scoped Chess.Generator.Scan.Geo Chess.Generator.Scan

abbrev Table := Victim.Exec.Box (List Offer)

@[noinline] def index (row : Raw) (cap : Int) (xs : List Offer) : Table :=
  let affordable := xs.filter fun x => decide (0≤x.fee ∧ x.fee≤cap)
  Victim.Exec.cache fun t =>
    if (Match.input row).escape t then affordable.filter (fun a => a.hits t)
    else []

variable {row : Raw} {f : Metric} {paid : Bool} {m : Mask} {u : Flags}
  {s : Check.State} {x : Bid} {b cap : Int} {gs : List Group} {a : Sq}

theorem visible (ok : extra f (Match.input row) x) (hit : x.hits a)
    (lo : 0≤x.fee) (hi : x.fee≤cap) :
    ∃ g ∈ (index row cap (extras row f)).run a, Linked g x := by
  obtain ⟨g,m,link⟩ := extra_hit ok
  have esc : (Match.input row).escape a := by
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ok
    exact (Exists.elim hit fun _ h => h.2.1)
  have affordable : 0≤g.fee ∧ g.fee≤cap := by rw [link.2.2.2]; exact ⟨lo,hi⟩
  simp only [index,Victim.Exec.cache_eq,if_pos esc]
  exact ⟨_,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨m,decide_eq_true affordable⟩,
    (link.2.2.1 _).mpr hit⟩,link⟩

def finish (table : Table) (f : Metric) : Nat → Check.State → Int → Bool
  | 0,s,b => s.first.isNone && s.enough f b
  | n+1,s,b =>
    match s.first with
    | none => s.enough f b
    | some a => (table.run a).any fun g =>
      s.pays g b && finish table f n (s.add g) (b-g.fee)

theorem complete (h : Finish f (Match.input row) cap m u b) (v : Same s m u)
    {n : Nat} (fuel : s.size ≤ n) :
    finish (index row cap (extras row f)) f n s b=true := by
  induction h generalizing s n with
  | done clear ask =>
    obtain ⟨none,paid⟩ := v.done (f:=f) clear ask
    cases n <;> simp [finish,none,paid]
  | @next m u b t x pick _ off vis hit ok lo fits _ ih =>
    obtain ⟨g,mem,link⟩ := visible off hit lo vis
    have first := v.first.trans pick
    have dec := decreases first ((link.2.2.1 _).mpr hit)
    cases n with
    | zero => omega
    | succ n =>
      rw [finish,first]
      exact List.any_eq_true.mpr ⟨g,mem,Bool.and_eq_true_iff.mpr
        ⟨v.pays link ok lo fits,by rw [link.2.2.2]; exact ih (v.add link) (by omega)⟩⟩

def choose (table : Table) (f : Metric) : List Group → Check.State → Int → Bool
  | [],s,b => finish table f s.size s b
  | g::gs,s,b =>
    let cap := b+g.floor
    g.offers.any fun a => admits s a cap && choose table f gs (s.add a) (cap-a.fee)

theorem choose_ok (h : Select f (Match.input row) cap (gs.map Group.rack) m u b)
    (v : Same s m u) :
    choose (index row cap (extras row f)) f gs s b=true := by
  induction gs generalizing m u b s with
  | nil =>
    cases h with
    | finish tail => exact complete tail v (Nat.le_refl _)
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

def run (row : Raw) (f : Metric) (prepaid : Bool) (budget : Int) : Bool :=
  let net := budget - Ledger.total (debit row f)
  if 0 ≤ net then
    let layout := build row f (Generator.Scan.Geo.jobs row) net
    if 0 ≤ layout.2 then
      let table := index row layout.2 (extras row f)
      choose table f (sorted layout.1) (beginAt row f prepaid) layout.2
    else false
  else false

theorem run_ok (h : passes f (Match.input row) paid b) :
    run row f paid b=true := by
  simp only [run,debit_eq,Generator.Scan.Geo.jobs_eq]
  let net := afterClaims f (Match.input row) b
  obtain ⟨_,nonneg,select⟩ := h.2.2 _ _ _ (built row f _ net) (sorted_perm _)
  change (if 0 ≤ net then (if 0 ≤ (build row f (jobs (Match.input row)) net).2 then _ else _) else _) = true
  rw [if_pos h.1,if_pos nonneg]
  exact choose_ok select (begins _ _ _)

#print axioms run_ok
end Chess.Post.Check.Index
