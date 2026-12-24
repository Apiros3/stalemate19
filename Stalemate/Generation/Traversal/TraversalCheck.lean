import Stalemate.Generation.Traversal.TraversalCapture
import Stalemate.Generation.Traversal.TraversalPlain
namespace Chess.Generator.Scan.Sprint
open Chess.Cpp Chess.Post Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp Cover
open scoped Geo Chess.Generator.Scan
open Chess.Post.Check
set_option maxHeartbeats 1800000
set_option maxRecDepth 23000

variable {r : Raw} (v : BoardView r)

def BoardView.charge (f : Metric) (a : Sq) :=
  if v.cap.eval a=true ∧ a.2<6 then f.claim else 0

theorem BoardView.charge_eq (f : Metric) : v.charge f=Check.debit r f := by
  funext a; simp only [charge,Check.debit,v.cap.spec]

def BoardView.bid (f : Metric) (a : Sq) (z : Kind) (tag : Tag) (rest : Offer) : Offer :=
  ⟨tag::rest.men,max (f.grade a z tag) rest.level,
    fun t => v.esc.eval t && v.see a z t || rest.hits t,
    (f.cost a z tag:Int)-v.charge f a+rest.fee⟩

theorem BoardView.bid_eq (f : Metric) : v.bid f=enter r f := by
  funext a z tag rest; simp only [bid,v.charge_eq,enter,Field.val,v.hit,andDec]

def BoardView.options (f : Metric) (allow : Sq → Kind → Tag → Bool) : List Sq → List Offer
  | [] => [empty]
  | a::xs =>
    let tail := BoardView.options f allow xs
    Cover.kinds.flatMap fun kind =>
      (candidates a kind).flatMap fun u =>
        if accepted r f a kind u && allow a kind u then
          (tail.filter fun g => decide (u ∉ g.men)).map (v.bid f a kind u)
        else []

theorem BoardView.options_eq (f : Metric) (allow : Sq → Kind → Tag → Bool) (xs : List Sq) :
    v.options f allow xs=Check.pool r f allow xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [options,Check.pool,ih,v.bid_eq,byTags]

def BoardView.need (f : Metric) : Job → List Offer
  | .single t => v.options f (fun _ _ _ => true) (squares.filter fun u => decide (u=t))
  | .pin t => squares.flatMap fun a =>
    if v.ray t a then
      v.options f (fun u z _ => decide (u=a → (Match.input r).align t z))
        (squares.filter (fun u => decide (u=a ∨ (v.ray t u=true ∧ v.cap.eval u=true))))
    else []

theorem BoardView.need_eq (f : Metric) (j : Job) : v.need f j=required r f j := by
  cases j <;> simp only [need,required,v.options_eq,v.ray_spec,Field.spec,Input.shared]

def BoardView.layout (f : Metric) : List Job → Int → List Check.Group × Int
  | [],b => ([],b)
  | j::js,b =>
    let ys := (v.need f j).filter (fun a => decide (a.fee≤b))
    let g := (⟨ys,cheapest ys⟩ : Check.Group)
    let rest := BoardView.layout f js (b-g.floor)
    (g::rest.1,rest.2)

theorem BoardView.layout_eq (f : Metric) (js : List Job) (b : Int) : v.layout f js b=build r f js b := by
  induction js generalizing b with
  | nil => rfl
  | cons a xs ih => simp only [layout,build,Check.group,ih,v.need_eq]

def BoardView.oneBid (f : Metric) (a : Sq) (z : Kind) (u : Tag) :=
  if accepted r f a z u && decide (f.low a ≤ f.cost a z u) then [v.bid f a z u empty] else []

def BoardView.aim (f : Metric) (t a : Sq) :=
  if v.free.get.eval a then
    kinds.flatMap fun z => if v.see a z t then (candidates a z).flatMap (v.oneBid f a z) else []
  else []

@[noinline] def BoardView.table (f : Metric) : Check.Fast.Table :=
  Victim.Exec.cache fun t => Thunk.mk fun _ =>
    if v.esc.eval t then squares.flatMap (v.aim f t) else []

theorem BoardView.table_eq (f : Metric) : v.table f=Check.Fast.table r f := by
  have h (a : Sq) (z : Kind) : (candidates a z).flatMap (v.oneBid f a z)=tags.flatMap (Check.Fast.submitOne r f a z) := by
    have e := byTags r f a z (fun u => decide (f.low a ≤ f.cost a z u)) (fun u => [enter r f a z u empty])
    unfold oneBid Check.Fast.submitOne
    rw [v.bid_eq]
    exact e
  have e : v.aim f=Check.Fast.aiming r f := by
    funext t a; simp only [aim,Check.Fast.aiming,h,v.see_spec,Field.spec]
  simp only [table,Check.Fast.table,e,Field.spec]

def BoardView.trial (jobs : List Job) (f : Metric) (paid : Bool) (budget : Int) :=
  let net := budget - Ledger.total (v.charge f)
  if 0 ≤ net then
    let lay := v.layout f jobs net
    if 0 ≤ lay.2 then
      let s : Check.State := ⟨v.esc.eval,[],if paid then f.opening else 0⟩
      Check.Fast.choose (v.table f) f (sorted lay.1) s (Check.Fast.active s) lay.2
    else false
  else false

theorem BoardView.trial_eq (jobs : List Job) (f : Metric) (paid : Bool) (budget : Int) :
    v.trial jobs f paid budget=Check.Fast.trial r jobs f paid budget := by
  have h : v.esc.eval=(fun a => decide ((Match.input r).escape a)) := funext fun a => v.esc.val a
  simp only [trial,Check.Fast.trial,v.charge_eq,v.layout_eq,v.table_eq,h,Check.beginAt]
def BoardView.checks (st : GState) (d : Nat) :=
  let paid := decide (0<st.d)
  let strong := Tables.metric true r
  let spare := getF r 17 - getF r 22
  let left := levy true st d ((st.w:Int)-getF r 22)
  let right := levy true st d spare
  let jobs := v.assign
  v.trial jobs (Tables.metric false r) paid (levy false st d spare) &&
  v.trial jobs strong paid left &&
  (decide (left=right) || v.trial jobs strong paid right) &&
  let costs := Capture.Sprint.prices r
  v.trial jobs costs.2 paid
    (2*(9-st.losses)+getF r 17-costs.1-st.d)

theorem BoardView.checks_eq (st : GState) (d : Nat) : v.checks st d=Check.Fast.checks r st d := by
  simp only [checks,Check.Fast.checks,v.assign_eq,v.trial_eq,Capture.Sprint.prices_eq]
#print axioms BoardView.checks_eq
end Chess.Generator.Scan.Sprint
