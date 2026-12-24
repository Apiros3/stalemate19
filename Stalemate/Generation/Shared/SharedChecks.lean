import Stalemate.Generation.Shared.SharedPlain
import Stalemate.Generation.Shared.SharedRates
namespace Chess.Generator.Scan.Sprint
open scoped Geo Chess.Generator.Scan
open Chess.Cpp Chess.Post Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp Cover
open Chess.Post.Check
set_option maxHeartbeats 1800000
set_option maxRecDepth 23000
variable {r : Raw} (v : BoardView r)
def gradeAt (f : Metric) (z : Kind) (who : Tag) (c : Nat) :=
  if who=none then f.opening else
  if 0<c ∧ (z=knight ∨ z=pawn) then
    if f.half ∧ c=1 then 1 else f.opening
  else 0

@[noinline] def BoardView.makeBid (a : Sq) (z : Kind) (tag : Tag)
    (level : Nat) (fee : Int) (rest : Offer) : Offer :=
  ⟨tag::rest.men,max level rest.level,
    fun t => v.esc.eval t && v.see a z t || rest.hits t,fee+rest.fee⟩

theorem BoardView.makeBid_eq (f : Metric) (a : Sq) (z : Kind) (u : Tag) :
    v.makeBid a z u (gradeAt f z u (f.cost a z u)) ((f.cost a z u:Int)-v.charge f a)=v.bid f a z u := rfl

def BoardView.rushOptions (f : Metric) (allow : Sq → Kind → Tag → Bool) : List Sq → List Offer
  | [] => [empty]
  | a::xs =>
    let tail := BoardView.rushOptions f allow xs
    let charge := v.charge f a
    Cover.kinds.flatMap fun kind =>
      (candidates a kind).flatMap fun u =>
        if allow a kind u && accepted r f a kind u then
          let c := f.cost a kind u
          (tail.filter fun g => decide (u ∉ g.men)).map (v.makeBid a kind u (gradeAt f kind u c) ((c:Int)-charge))
        else []

theorem BoardView.rushOptions_eq (f : Metric) (allow : Sq → Kind → Tag → Bool) (ls : List Sq) :
    v.rushOptions f allow ls=v.options f allow ls := by
  induction ls with
  | nil => rfl
  | cons a xs ih => simp only [rushOptions,options,ih,v.makeBid_eq,Bool.and_comm]

def BoardView.rushOne (f : Metric) (a : Sq) (z : Kind) (u : Tag) :=
  if accepted r f a z u then
    let c := f.cost a z u
    if f.low a ≤ c then [v.makeBid a z u (gradeAt f z u c) ((c:Int)-v.charge f a) empty] else []
  else []

theorem BoardView.rushOne_eq (f : Metric) (a : Sq) (z : Kind) :
    v.rushOne f a z=v.oneBid f a z := by
  funext u
  simp only [rushOne,oneBid,v.makeBid_eq,Bool.and_eq_true,decide_eq_true_eq]
  split <;> simp_all

def directAim (t a : Sq) (z : Kind) :=
  decide (a≠t) && match z with
  | pawn => nextRank black a.2 t.2 && one a.1 t.1
  | knight => (one a.1 t.1 && two a.2 t.2) || (two a.1 t.1 && one a.2 t.2)
  | bishop => diag a t
  | rook => orth a t
  | queen => orth a t || diag a t
  | king => near a.1 t.1 && near a.2 t.2

theorem BoardView.directAim_of_see (t a : Sq) (z : Kind) (h : v.see a z t=true) :
    directAim t a z=true := by
  cases z <;> simp only [directAim,see,Bool.and_eq_true] at h ⊢ <;>
    first | exact h | exact ⟨h.1,h.2.1⟩

def allPairs := squares.flatMap fun a => kinds.map fun z => (a,z)
def aimPairs := Victim.Exec.cache fun t => allPairs.filter fun p => directAim t p.1 p.2

def BoardView.rushAim (f : Metric) (t : Sq) :=
  (aimPairs.run t).flatMap fun (a,z) =>
    if v.free.get.eval a && v.see a z t then (candidates a z).flatMap (v.rushOne f a z) else []

private theorem flatSame {α β : Type} (xs : List α) (f g : α → List β)
    (h : ∀ x, f x=g x) : xs.flatMap f=xs.flatMap g := by rw [funext h]

theorem BoardView.rushAim_eq (f : Metric) (t : Sq) : v.rushAim f t=squares.flatMap (v.aim f t) := by
  simp only [rushAim,aimPairs,Victim.Exec.cache_eq,flatGate,allPairs,List.flatMap_assoc,
    List.flatMap_map,Function.comp_apply,v.rushOne_eq]
  apply flatSame
  intro a
  unfold aim
  cases e : v.free.get.eval a with
  | false => simp
  | true =>
    simp only [if_true,Bool.true_and]
    apply flatSame
    intro z
    by_cases hit : v.see a z t=true
    · simp [hit,v.directAim_of_see t a z hit]
    · simp [hit]

@[noinline] def BoardView.rushTable (f : Metric) : Check.Fast.Table :=
  Victim.Exec.cache fun t => Thunk.mk fun _ =>
    if v.esc.eval t then v.rushAim f t else []

theorem BoardView.rushTable_eq (f : Metric) : v.rushTable f=v.table f := by
  simp only [rushTable,table,v.rushAim_eq]

def BoardView.rushNeed (f : Metric) : Job → List Offer
  | .single t => v.rushOptions f (fun _ _ _ => true) (spot t)
  | .pin t =>
    let shared := v.shared (.pin t)
    (v.side (.pin t)).flatMap fun a =>
      v.rushOptions f (fun u z _ => decide (u=a → (Match.input r).align t z)) (targets shared a)

theorem BoardView.rushNeed_eq (f : Metric) (j : Job) : v.rushNeed f j=v.need f j := by
  cases j with
  | single t => simp only [rushNeed,v.rushOptions_eq,need,spot_eq]
  | pin t =>
    have h (a : Sq) : targets (v.shared (.pin t)) a =
        squares.filter (fun u => decide (u=a ∨ (v.ray t u=true ∧ v.cap.eval u=true))) := by
      rw [targets_eq,v.shared_eq]
      apply List.filter_congr
      intro u hu
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,List.mem_filter,hu,Bool.and_eq_true,true_and,and_comm]
    simp only [rushNeed,v.rushOptions_eq,need,h,side_eq,flatGate]

def BoardView.rushLayout (f : Metric) : List Job → Int → List Check.Group × Int
  | [],b => ([],b)
  | j::js,b =>
    let ys := (v.rushNeed f j).filter (fun a => decide (a.fee≤b))
    let g := (⟨ys,cheapest ys⟩ : Check.Group)
    let rest := BoardView.rushLayout f js (b-g.floor)
    (g::rest.1,rest.2)

theorem BoardView.rushLayout_eq (f : Metric) (js : List Job) (b : Int) :
    v.rushLayout f js b=v.layout f js b := by
  induction js generalizing b with
  | nil => rfl
  | cons a xs ih => simp only [rushLayout,layout,ih,v.rushNeed_eq]

def BoardView.rushTrial (jobs : List Job) (f : Metric) (paid : Bool) (budget : Int) :=
  let net := budget - Ledger.total (v.charge f)
  if 0 ≤ net then
    let lay := v.rushLayout f jobs net
    if 0 ≤ lay.2 then
      let s : Check.State := ⟨v.esc.eval,[],if paid then f.opening else 0⟩
      Check.Fast.choose (v.rushTable f) f (sorted lay.1) s (Check.Fast.active s) lay.2
    else false
  else false

theorem BoardView.rushTrial_eq (jobs : List Job) (f : Metric) (paid : Bool) (budget : Int) :
    v.rushTrial jobs f paid budget=v.trial jobs f paid budget := by
  simp only [rushTrial,trial,v.rushLayout_eq,v.rushTable_eq]

def BoardView.rushChecks (st : GState) (d : Nat) :=
  let home := Rates.home r
  let paid := decide (0<st.d)
  let strong := Rates.metric true home
  let spare := getF r 17 - getF r 22
  let left := levy true st d ((st.w:Int)-getF r 22)
  let right := levy true st d spare
  let jobs := v.assign
  v.rushTrial jobs (Rates.metric false home) paid (levy false st d spare) &&
  v.rushTrial jobs strong paid left &&
  (decide (left=right) || v.rushTrial jobs strong paid right) &&
  let costs := Capture.Sprint.prices r
  v.rushTrial jobs costs.2 paid
    (2*(9-st.losses)+getF r 17-costs.1-st.d)

theorem BoardView.rushChecks_eq (st : GState) (d : Nat) : v.rushChecks st d=v.checks st d := by
  simp only [rushChecks,checks,Rates.metric_eq,v.rushTrial_eq]
#print axioms BoardView.rushChecks_eq
end Chess.Generator.Scan.Sprint
