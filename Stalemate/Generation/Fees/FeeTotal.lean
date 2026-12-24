import Stalemate.Generation.Fees.FeeSparse

/- First successful survivor charge. The reference's final failed
   probe is retained, and all tests use the same frozen geometry. -/
namespace Chess.Generator.Scan.Rapid.Origin
open Chess.Kind Chess.Ledger Chess.Endpoint Chess.Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp
open Chess.Cpp.Victim Chess.Cpp.Victim.Exec Chess.Cpp.Deaths
set_option maxHeartbeats 150000
set_option maxRecDepth 24000

private def answer (test : Nat → Bool) : Nat → Nat → List Nat
  | 0, used => if test used then [used] else []
  | fuel+1, used => if test used then [used] else answer test fuel (used+1)

private theorem answer_eq (test : Nat → Bool) (fuel used : Nat) :
    answer test fuel used =
      (let u := first test fuel used; if test u then [u] else []) := by
  induction fuel generalizing used with
  | zero => rfl
  | succ n ih =>
    cases e : test used <;> simp only [answer,first,e,Bool.false_eq_true,if_true,if_false,ih]

def counts := ((List.range 256).map pop).toArray

def population (e : Nat) : Nat :=
  if e < 256 then counts[e]?.getD 0 else pop e

theorem population_eq (e : Nat) : population e=pop e := by
  unfold population
  split
  · next yes => simp [counts,List.getElem?_range yes]
  · rfl

def visitBits (probe : Nat → Nat → Bool) (home spare : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, e =>
    let cost := 2 * population e
    if cost ≤ spare && probe e (spare - cost) then true
    else if spare < 2 then false
    else
      let next := (e + 256 - home) &&& home
      if next = 0 then false else visitBits probe home spare fuel next

theorem visitBits_eq (probe : Nat → Nat → Bool) (home spare fuel e : Nat) :
    visitBits probe home spare fuel e=Survivor.visit probe home spare fuel e := by
  induction fuel generalizing e with
  | zero => rfl
  | succ n ih => simp only [visitBits,Survivor.visit,population_eq,ih]

def attempt (f : Sq → Bool) (base : Nat) (probe : Nat → Nat → Bool) (budget : Nat) :=
  if budget < 2 * base then false
  else visitBits probe (pack 8 fun i => f (i,0)) (budget - 2 * base) 256 0

theorem attempt_eq (f : Sq → Bool) (base : Nat) (probe : Nat → Nat → Bool) :
    attempt f base probe = Survivor.run (mask f) base probe := by
  funext budget
  simp only [attempt,Survivor.run,visitBits_eq,pack_eq,mask]

structure Probe where
  run : Nat → Bool

@[noinline] def prepare (w : Fast.Work) (e weight fixedCost : Nat) : Probe :=
  let extra := unpack e
  let t := table w.cs w.tg e
  let bill := survivorBill t extra w.tg
  let metered := delayed fun _ =>
    let r := initialMask t w.tg extra w.q w.l 0
    sparse (Fast.Peel.markLive t extra w.q w.l r) (scanOrder w.tg)
  let effect := 2 * population e
  ⟨fun left =>
    let funds := weight + left + 2*fixedCost + effect
    if bill ≤ funds then
      let r := initialMask t w.tg extra w.q w.l (funds-bill)
      trial t w.q metered.get.run (scanOrder w.tg) 65 r
    else false⟩

theorem mark_same (w : Fast.Work) (e : Nat) (t : Deaths.Table) (k : Nat) :
    Fast.Peel.markLive t (unpack e) w.q w.l (initialMask t w.tg (unpack e) w.q w.l 0) =
      Fast.Peel.markLive t (unpack e) w.q w.l (initialMask t w.tg (unpack e) w.q w.l k) := by
  funext s
  simp only [Fast.Peel.markLive,Fast.Peel.live,initialMask]

theorem prepare_eq (w : Fast.Work) (e : Nat) (h : w.tg=actual w.q w.l) (s : SupportedRow w) :
    (prepare w e (Keys.spend (codes w.tg) w.cs) (forced w.cs w.tg)).run =
      memoPlay w.cs w.q w.l w.tg e := by
  rw [←Fast.Work.more_eq w]
  funext left
  simp only [prepare,population_eq,table_eq,delayed,Thunk.get,sparse_eq,Fast.Work.tryMore,cache_eq,trial_eq _ (s _ _ _),show codes w.tg=signature w.q w.l from
    h ▸ codes_eq w.q w.l]
  split
  · rw [mark_same w e (w.table e) (Keys.spend (signature w.q w.l) w.cs + left + 2*forced w.cs w.tg + 2*pop e - survivorBill (w.table e) (unpack e) w.tg)]
  · rfl

@[noinline] def charge (w : Fast.Work) (limit : Nat) : List Nat :=
  let weight := Keys.spend (codes w.tg) w.cs
  let base := forced w.cs w.tg
  let zero := delayed fun _ => prepare w 0 weight base
  let probe := fun e => (if e=0 then zero.get else prepare w e weight base).run
  let test := attempt (optional w.cs w.tg) base probe
  answer test (limit+1) 0

theorem charge_eq (w : Fast.Work) (limit : Nat) (h : w.tg=actual w.q w.l) (s : SupportedRow w) :
    charge w limit =
      let probe := memoPlay w.cs w.q w.l w.tg
      let test := Survivor.run (mask (optional w.cs w.tg)) (forced w.cs w.tg) probe
      let u := first test (limit+1) 0
      if test u then [u] else [] := by
  have same (e weight base : Nat) :
      (if e=0 then (delayed fun _ => prepare w 0 weight base).get else prepare w e weight base)
        =prepare w e weight base := by
    split
    · subst e; rfl
    · rfl
  simp only [charge,attempt_eq,same,prepare_eq w _ h s,answer_eq]

def view (tg : Targets) (own : Sq → Option Sq) : Pos :=
  { start with board := fun s =>
      ((own s).bind tg).map (fun t => (white,t.kind)) }

def ident (own : Sq → Option Sq) : Labels :=
  fun s => ⟨(own s).getD s,0,0⟩

@[noinline] def price (cs : Option Bool) (limit : Nat) (a : Raw) :=
  let tg := rowTargets a
  let own := (owners tg).run
  let t := (sparse (fixed tg own) origins).run
  if initial (Fast.blank cs) t then
    charge ⟨cs,view tg own,ident own,t⟩ limit
  else []

theorem price_eq (cs : Option Bool) (limit : Nat) :
    price cs limit = scanPrefix cs limit := by
  funext a
  simp only [price,sparse_eq,cache_eq,owners_eq,fixed_eq,initial_eq,scanPrefix,fastAffordable_eq,
    affordable,Fast.blank_eq]
  change (if initOK _ _ _ then charge ⟨cs,position (rowTargets a),identities (rowTargets a),_⟩ limit
    else [])=_
  rw [charge_eq _ _ rfl (support _ _)]
  dsimp only
  split
  · next yes => rw [yes,Bool.true_and]
  · next no => rw [Bool.eq_false_iff.mpr no,Bool.false_and];rfl

#print axioms price_eq
end Chess.Generator.Scan.Rapid.Origin
