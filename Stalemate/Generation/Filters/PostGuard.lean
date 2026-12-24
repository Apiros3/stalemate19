import Stalemate.Generation.Filters.PostReserve
import Stalemate.Certificate.Batch
/-! Guarded versions of the post-filter interfaces. Only the joint obligation
    changes. The original Accepted and archive semantics are retained. -/
namespace Chess.Post.Guard
open Ledger Endpoint Generator Generator.Cpp Cpp Kind Reconstruct
noncomputable section
section
variable {p q : Pos} {l r : Labels} {ms : List Move}
    {cs : Option Bool} {n : Nat} {st : GState} {sub : List Sq} {f : Metric}
    {k : Nat} {chosen : Mask} {prepaid : Bool} {bound : Int}

theorem capture_cover {row : Raw} (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2≤ms.length)
    (limit : ms.length ≤ n) (h : ThroughPlans q l cs st sub) (pr : Printed n st sub cs q l row)
    (people : Persons q l r)
    (rates : Rates f (atEnd q st sub) q r) (first : f.opening=2)
    (tr : Guard.Safe (Victim.surface cs q l (getF row 17)) (sheet f)) :
    passes f (atEnd q st sub) (decide (0<st.d)) (captureFee cs q l st row) := by
  have money := Guard.weighted size pl len limit h pr tr
  have base : finalCost (sheet f) q l ≤ captureFee cs q l st row := by
    unfold captureFee finalCost alive
    omega
  apply via_funds (Cover.atCall h) people rates base (credit people base ?_)
  intro chosen _ dies k _ neg low
  have funded := Guard.reserve size pl len limit h pr tr dies low
  simp only [decide_eq_false_iff_not] at neg
  unfold captureFee
  omega

structure Capture (f : Metric) (cs : Option Bool) (q : Pos) (l : Labels)
    (i : Cover.Input) (row : Raw) : Prop where
  normalized : f.opening=2
  costs : Guard.Safe (Victim.surface cs q l (getF row 17)) (sheet f)
  rates : ∀ r, Persons q l r → Rates f i q r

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

end
open Cpp.Survivor
variable {q : Pos} {l : Labels} {cs : Option Bool} {st : GState} {sub : List Sq}
    {n : Nat} {row : Raw} {rows : List Raw} {f : Filters} {ms : List Move}

structure Local (f : Filters) (q : Pos) (l : Labels) (cs : Option Bool) (st : GState)
    (sub : List Sq) (row : Raw) : Prop where
  heavy : Static true f.strong cs q l (atEnd q st sub)
  light : Static false f.light cs q l (atEnd q st sub)
  captured : Capture f.capture cs q l (atEnd q st sub) row
  input : f.matching.i=atEnd q st sub
  forbidden : f.matching.forbidden=Match.forbidden f.matching.i q
  layout : ∀ j, j ∈ f.matching.jobs ↔ f.matching.needed j
  once : f.matching.jobs.Nodup
  gifts : f.matching.drops=st.d
  receipts : ∀ r, Persons q l r → ∃ xs, Match.Receipts f.matching q r
    (freeWhite row).toNat (leftQuiet st) (leftBlack q l) xs

theorem accepted (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2≤ms.length) (lim : ms.length≤n)
    (ready : ReadyRow n (cppPaths.paths cs (actual q l)) q l cs st sub)
    (e : Local f q l cs st sub (recordRow n q l cs st sub)) :
    Accepted f q l cs st sub (recordRow n q l cs st sub) := by
  have h := ready.gen.through
  have v : Cover.Valid f.matching.i q := e.input.symm ▸ Cover.atCall h
  have g : Match.Geometry f.matching q :=
    ⟨v,e.layout,e.once,fun _ a => by rw [e.forbidden]; exact Match.safe v a⟩
  have first : startAt n=start ∨ startAt n=darkStart := by
    rcases size with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  obtain ⟨r,people⟩ := persons_of_trace pl.trace first (by omega)
  obtain ⟨xs,bills⟩ := e.receipts r people
  refine ⟨four size pl len lim h ready.spec e.heavy e.light e.captured,?_,?_,
    Match.assign g people bills⟩
  · unfold freeWhite recordRow
    rw [ready.spec.spare,emit,show 22=16+6 from rfl,tail_at]
    change 0 ≤ (st.w:Int)-(18-(n:Int)) - (used (cppPaths.paths cs (actual q l)) cs q l st.w:Int)
    have room := ready.corrected
    omega
  · have price := ready.guards.price
    have a : 0 ≤ Generator.Cpp.cap (block st sub) := nonneg_count _
    have d : 0 ≤ Generator.Cpp.surcharge (block st sub) := nonneg_count _
    omega

/-- The two remaining links for the post-plans filters. The second is
    the exhaustive file generation obligation, given successful tests. -/
structure Pipeline (n : Nat) (rows : List Raw) (engine : Raw → Filters) : Prop where
  details : ∀ q l cs s sub ms, Plans cs (startAt n) birth ms q l →
    2 ≤ ms.length → ms.length ≤ n →
    InitialGuards (cppPaths.empty cs) q l →
    ReadyRow n (cppPaths.paths cs (actual q l)) q l cs s sub →
    let x := recordRow n q l cs s sub
    Local (engine x) q l cs s sub x
  saved : ∀ q l cs s sub, InitialGuards (cppPaths.empty cs) q l →
    ReadyRow n (cppPaths.paths cs (actual q l)) q l cs s sub →
    let x := recordRow n q l cs s sub
    Accepted (engine x) q l cs s sub x → x ∈ rows

theorem Pipeline.retains {engine : Raw → Filters} (p : Pipeline n rows engine)
    (size : n=17 ∨ n=18) : Victim.Retains n rows := by
  intro q l cs s sub ms pl len lim init ready
  have details := p.details q l cs s sub ms pl len lim init ready
  exact p.saved q l cs s sub init ready (accepted size pl len lim ready details)

open Verification
theorem minimum (odd : Batch 17) (even : Batch 18)
    (oddCoverage : Guard.Pipeline 17 odd.rows odd.engine)
    (evenCoverage : Guard.Pipeline 18 even.rows even.engine)
    (oddOK : odd.check = true) (evenOK : even.check = true) :
    LeastStalemate 19 := by
  obtain ⟨oa,os⟩ := Bool.and_eq_true_iff.mp oddOK
  obtain ⟨ea,es⟩ := Bool.and_eq_true_iff.mp evenOK
  exact Indexed.minimum (oddCoverage.retains (.inl rfl)) (evenCoverage.retains (.inr rfl))
    (Victim.Exec.checkFiles_ok oa) (Victim.Exec.checkFiles_ok ea) os es

#print axioms minimum
end
end Chess.Post.Guard
