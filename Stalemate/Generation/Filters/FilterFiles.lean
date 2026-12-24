import Stalemate.Generation.Matching.FilterForbidden
import Stalemate.Search.Victims.DeathChecked

namespace Chess.Post
open Ledger Endpoint Generator Generator.Cpp Cpp Cpp.Survivor Reconstruct
noncomputable section

namespace Match
variable {p : Table} {q : Pos} {r l : Labels} {w z b : Nat}

structure Bill (p : Table) (q : Pos) (r : Labels) (a : Pay) : Prop where
  living : alive q a.x
  label : a.who=man q r a.x
  colour : a.kind=Cover.colourAt q a.x
  admitted : p.admissible a
  low : a.x.2<6 → 0<a.moves
  opens : a.opens=true → a.quiet
  link : a.victim≠none → 0<a.moves
  zero : a.victim=none → a.cost=0

theorem Bill.valid {a : Pay} (e : Bill p q r a) (g : Geometry p q) (h : Persons q l r) :
    Valid p a := by
  refine ⟨e.admitted,g.free e.living,?_,?_,e.low,e.opens,e.link,e.zero⟩
  · rw [e.label,e.colour]
    exact h.genuine e.living
  · rw [g.valid.king,e.colour]
    obtain ⟨on,k,occ⟩ := e.living
    rw [Cover.colourAt,occ]
    exact g.valid.terminal.no_check on occ

structure Receipts (p : Table) (q : Pos) (r : Labels) (w z b : Nat) (xs : List Pay) : Prop where
  entries : ∀ x ∈ xs, Bill p q r x
  present : ∀ a, alive q a → ∃ x ∈ xs, x.x=a
  apart : xs.Pairwise fun a b => a.x≠b.x ∧ ∀ v, a.victim=some v → b.victim≠some v
  funds : Funds p xs w z b false

def success (p : Table) (w z b : Nat) :=
  0<z ∧ (∀ j ∈ p.jobs, ∃ x, listed p w z b x j) ∧
    ∃ n, Go p w z b n p.jobs [] w z b false

theorem assign {xs : List Pay} (g : Geometry p q) (h : Persons q l r)
    (rc : Receipts p q r w z b xs) : success p w z b := by
  have legal : ∀ x ∈ xs, Valid p x := fun x hx => (rc.entries x hx).valid g h
  have unique : xs.Pairwise Pay.separate := by
    apply rc.apart.imp_of_mem
    intro x y hx hy ne
    refine ⟨?_,ne⟩
    rw [(rc.entries x hx).label,(rc.entries y hy).label]
    exact fun eq => ne.1 (h.unique (rc.entries x hx).living (rc.entries y hy).living eq)
  have cov : Covers p xs p.jobs := by
    intro j hj
    obtain ⟨a,aliveA,yes⟩ := g.target hj
    obtain ⟨x,mem,loc⟩ := rc.present a aliveA
    exact ⟨x,mem,yes x loc (by rw [(rc.entries x mem).colour,loc])⟩
  have lists := generate g legal cov rc.funds
  refine ⟨(rc.funds.check legal).1 rfl,?_,xs.length,complete g legal cov rc.funds
    (fun _ hj => hj) g.once unique (by simp) lists _ (Nat.le_refl _)⟩
  intro j hj
  obtain ⟨x,mem,hit⟩ := cov j hj
  exact ⟨x,lists x mem j hj hit⟩
end Match

structure Filters where
  strong : Metric
  light : Metric
  capture : Metric
  matching : Match.Table

variable {q : Pos} {l : Labels} {cs : Option Bool} {st : GState} {sub : List Sq}
    {n : Nat} {row : Raw} {rows : List Raw} {f : Filters} {ms : List Move}

def freeWhite (row : Raw) := getF row 17 - getF row 22
def leftQuiet (st : GState) := (9-st.losses).toNat
def leftBlack (q : Pos) (l : Labels) := 9-Generator.drops true (signature q l)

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

structure Accepted (f : Filters) (q : Pos) (l : Labels) (cs : Option Bool) (st : GState)
    (sub : List Sq) (row : Raw) : Prop where
  covers : FourTests f.strong f.light f.capture q l cs st sub row
  white : 0≤freeWhite row
  black : Generator.drops true (signature q l)≤9
  matching : Match.success f.matching (freeWhite row).toNat (leftQuiet st) (leftBlack q l)

abbrev recordRow (n : Nat) (q : Pos) (l : Labels) (cs : Option Bool) (st : GState)
    (sub : List Sq) := emit n (cppPaths.paths cs (actual q l)) q l cs st sub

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

structure Files (n : Nat) (rows : List Raw) (engine : Raw → Filters)
    (pot : Raw → Potential) (hash : Cpp.Node → Nat) : Prop where
  generation : Pipeline n rows engine
  prices : Victim.Audited rows pot
  negative : Cpp.negative n rows pot hash=true

theorem minimum {odd even : List Raw} {u v : Raw → Potential}
    {a b : Cpp.Node → Nat} {s t : Raw → Filters}
    (oddOK : Files 17 odd s u a) (evenOK : Files 18 even t v b) :
    LeastStalemate 19 :=
  Victim.minimum_of_files
    (odd:=odd) (even:=even) (u:=u) (v:=v) (a:=a) (b:=b)
    ⟨oddOK.generation.retains (.inl rfl),oddOK.prices,oddOK.negative⟩
    ⟨evenOK.generation.retains (.inr rfl),evenOK.prices,evenOK.negative⟩

#print axioms Match.assign
#print axioms accepted
#print axioms Pipeline.retains
#print axioms minimum
end
end Chess.Post
