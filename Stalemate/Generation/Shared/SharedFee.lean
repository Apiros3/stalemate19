import Stalemate.Generation.Fees.FeeSolo
namespace Chess.Generator.Scan.Rapid.RushFee
open Chess.Kind Chess.Ledger Chess.Endpoint Chess.Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp
open Chess.Cpp.Victim Chess.Cpp.Victim.Exec Chess.Cpp.Deaths
open Origin
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

local instance (cs : Option Bool) (s : Sq) : Decidable (Strip cs s) := by
  unfold Strip; infer_instance
local instance (d : Deaths.Table) (l : Labels) (s : Sq) : Decidable (Active d l s) := by
  unfold Active; infer_instance

def castle (d : Deaths.Table) (q : Pos) (l : Labels) (order : List Sq) (r : Residual) :=
  r.castle && order.all fun s =>
    decide ((Fast.Peel.live r q s).isSome=true →
      (involved d.mode (l s).origin=true ∧ s=refSquare d.mode (l s).origin ∧ ¬Active d l s) ∨
      (involved d.mode (l s).origin=false ∧ ¬Strip d.mode s))

def before (d : Deaths.Table) (q : Pos) (l : Labels) (order : List Sq) (r : Residual) :=
  if castle d q l order r then stripPair r d l else r

theorem before_eq {d : Deaths.Table} {q : Pos} {l : Labels} {order : List Sq} {r : Residual}
    (h : Supported q order r) : before d q l order r=pre d q l r := by
  have c : castle d q l order r=true ↔ PeelCastle d r q l := by
    simp only [castle,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Fast.Peel.present,PeelCastle]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨a,fun s z m => b s (h s z m) ⟨z,m⟩⟩
    · rintro ⟨a,b⟩
      exact ⟨a,fun s _ ⟨z,m⟩ => b s z m⟩
  by_cases g : castle d q l order r=true
  · simp only [before,g,if_true,pre,if_pos (c.mp g)]
  · simp only [before,if_neg g,pre,if_neg (mt c.mpr g)]

def runTrial (d : Deaths.Table) (q : Pos) (l : Labels) (order : List Sq) : Nat → Residual → Bool
  | 0,w => !(due d q l order w)
  | n+1,w =>
    let first := before d q l order w
    let next := sweepChanged d q l order first
    if ¬due d q l order next.2 then true
    else if next.1 then runTrial d q l order n next.2 else false

theorem runTrial_eq {d : Deaths.Table} {q : Pos} {l : Labels} {order : List Sq} {r : Residual}
    (n : Nat) (h : Supported q order r) : runTrial d q l order n r=trial d q l order n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    obtain ⟨supported,_,same⟩ := sweep_eq (d:=d) (l:=l) order (pre_mem (d:=d) (l:=l) h)
    simp only [runTrial,Origin.trial,before_eq h,same,ih supported]

@[noinline] def setup (w : Fast.Work) (e weight fixedCost : Nat) : Probe :=
  let extra := unpack e
  let t := table w.cs w.tg e
  let bill := survivorBill t extra w.tg
  let order := delayed fun _ => scanOrder w.tg
  let metered := delayed fun _ =>
    let r := initialMask t w.tg extra w.q w.l 0
    sparse (Fast.Peel.markLive t extra w.q w.l r) order.get
  let effect := 2 * population e
  ⟨fun left =>
    let funds := weight + left + 2*fixedCost + effect
    if bill ≤ funds then
      let r := initialMask t w.tg extra w.q w.l (funds-bill)
      runTrial t w.q metered.get.run order.get 65 r
    else false⟩

theorem setup_eq (w : Fast.Work) (e wt base : Nat) (s : SupportedRow w) :
    setup w e wt base = Origin.prepare w e wt base := by
  simp only [setup,Origin.prepare,delayed,Thunk.get,runTrial_eq _ (s _ _ _)]

def tryBudget (home : Thunk Nat) (base : Nat) (probe : Nat → Nat → Bool) (budget : Nat) :=
  if budget < 2 * base then false
  else
    let spare := budget-2*base
    if spare<2 then probe 0 spare else visitBits probe home.get spare 256 0

theorem tryBudget_eq (f : Sq → Bool) (base : Nat) (probe : Nat → Nat → Bool) :
    tryBudget (delayed fun _ => Origin.pack 8 fun i => f (i,0)) base probe=attempt f base probe := by
  funext budget
  unfold tryBudget attempt
  split
  · rfl
  · dsimp only [delayed,Thunk.get]
    split
    · next yes =>
      rw [visitBits]
      have eq : population 0=0 := by decide
      simp [eq,yes]
    · rfl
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

@[noinline] def runCharge (w : Fast.Work) (limit : Nat) : List Nat :=
  let weight := Keys.spend (codes w.tg) w.cs
  let base := forced w.cs w.tg
  let zero := delayed fun _ =>  setup w 0 weight base
  let probe := fun e => (if e=0 then zero.get else  setup w e weight base).run
  let test := tryBudget (delayed fun _ => Origin.pack 8 fun i => optional w.cs w.tg (i,0)) base probe
  answer test (limit+1) 0

theorem runCharge_eq (w : Fast.Work) (limit : Nat) (h : w.tg=actual w.q w.l) (s : SupportedRow w) :
    runCharge w limit =
      let probe := memoPlay w.cs w.q w.l w.tg
      let test := Survivor.run (mask (optional w.cs w.tg)) (forced w.cs w.tg) probe
      let u := first test (limit+1) 0
      if test u then [u] else [] := by
  have same (e weight base : Nat) :
      (if e=0 then (delayed fun _ =>  setup w 0 weight base).get else  setup w e weight base)
        = setup w e weight base := by
    split
    · subst e; rfl
    · rfl
  simp only [runCharge,tryBudget_eq,attempt_eq,same]
  simp only [setup_eq _ _ _ _ s,prepare_eq w _ h s,answer_eq]

@[noinline] def feePrice (cs : Option Bool) (limit : Nat) (a : Raw) :=
  let tg := rowTargets a
  let own := (owners tg).run
  let t := (sparse (fixed tg own) origins).run
  if initial (Fast.blank cs) t then
    runCharge ⟨cs,view tg own,ident own,t⟩ limit
  else []

theorem feePrice_eq (cs : Option Bool) (limit : Nat) :
    feePrice cs limit = scanPrefix cs limit := by
  funext a
  simp only [feePrice,sparse_eq,cache_eq,owners_eq,fixed_eq,initial_eq,scanPrefix,fastAffordable_eq,
    affordable,Fast.blank_eq]
  change (if initOK _ _ _ then runCharge ⟨cs,position (rowTargets a),identities (rowTargets a),_⟩ limit
    else [])=_
  rw [runCharge_eq _ _ rfl (support _ _)]
  dsimp only
  split
  · next yes => rw [yes,Bool.true_and]
  · next no => rw [Bool.eq_false_iff.mpr no,Bool.false_and];rfl

end Chess.Generator.Scan.Rapid.RushFee

namespace Chess.Generator.Scan.Sprint
open Rapid
@[noinline] def rushFee (x : Run) (cs : Option Bool) : List Nat :=
  (Chess.Cpp.alternatives (feeKey x)).flatMap (RushFee.feePrice cs x.s.w)

theorem rushFee_eq (x : Run) (cs : Option Bool) : rushFee x cs=soloFee x cs := by
  simp only [rushFee,soloFee,RushFee.feePrice_eq,Origin.price_eq]
#print axioms rushFee_eq
end Chess.Generator.Scan.Sprint
