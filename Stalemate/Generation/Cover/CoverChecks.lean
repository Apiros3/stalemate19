import Stalemate.Generation.Cover.CheckOffers
/-! The mandatory search follows the existing order. A later optional
    bid is looked up by escape square. The initial escape list suffices,
    since no search step can introduce a new escape. -/
namespace Chess.Post.Check.Fast
open Ledger Endpoint Kind Cpp Generator.Cpp Generator.Cpp.Cover
open scoped Chess.Generator.Scan.Geo Chess.Generator.Scan
set_option maxHeartbeats 950000
set_option maxRecDepth 19000

def active (s : Check.State) := Branch.bitOrder.filter s.left
def residual (xs : List Sq) (g : Offer) := xs.filter fun t => !g.hits t

theorem residual_eq (s : Check.State) (g : Offer) :
    residual (active s) g=active (s.add g) := by
  unfold residual active
  rw [List.filter_filter]
  apply List.filter_congr
  intro t _
  exact Bool.and_comm _ _

theorem first_eq (s : Check.State) : (active s).head?=s.first := by
  unfold active Check.State.first
  generalize Branch.bitOrder=l
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.find?_cons,List.filter_cons]
    cases s.left u <;> first | exact ih | rfl

def finish (tb : Table) (f : Metric) : Nat → Check.State → List Sq → Int → Bool
  | 0,s,xs,b => xs.head?.isNone && s.enough f b
  | n+1,s,xs,b =>
    match xs.head? with
    | none => s.enough f b
    | some t => (tb.run t).get.any fun g =>
      s.pays g b && finish tb f n (s.add g) (residual xs g) (b-g.fee)

private theorem withFilter {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.filter p).any q=xs.any (fun a => p a && q a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_filter,Bool.and_eq_true_iff,and_assoc]

theorem finish_eq (row : Raw) (f : Metric) (n : Nat) (s : Check.State) (b : Int) :
    finish (table row f) f n s (active s) b=optional (extras row f) f n s b := by
  induction n generalizing s b with
  | zero => rw [finish,optional,first_eq]
  | succ n ih =>
    rw [finish,optional,first_eq]
    cases s.first with
    | none => rfl
    | some t =>
      simp only [table_eq,withFilter,residual_eq,ih,Bool.and_assoc]

def choose (tb : Table) (f : Metric) : List Group → Check.State → List Sq → Int → Bool
  | [],s,xs,b => finish tb f xs.length s xs b
  | g::gs,s,xs,b =>
    let cap := b+g.floor
    g.offers.any fun a => admits s a cap &&
      choose tb f gs (s.add a) (residual xs a) (cap-a.fee)

theorem choose_eq (row : Raw) (f : Metric) (gs : List Group) (s : Check.State) (b : Int) :
    choose (table row f) f gs s (active s) b=Check.choose (extras row f) f gs s b := by
  induction gs generalizing s b with
  | nil =>
    rw [choose,Check.choose,finish_eq];rfl
  | cons g gs ih => simp only [choose,Check.choose,residual_eq,ih]

def trial (row : Raw) (jobs : List Job) (f : Metric) (paid : Bool) (budget : Int) :=
  let net := budget - Ledger.total (debit row f)
  if 0 ≤ net then
    let layout := build row f jobs net
    if 0 ≤ layout.2 then
      let s := beginAt row f paid
      choose (table row f) f (sorted layout.1) s (active s) layout.2
    else false
  else false

theorem trial_eq (row : Raw) (f : Metric) (paid : Bool) (budget : Int) :
    trial row (Generator.Scan.Geo.jobs row) f paid budget=pruned row f paid budget := by
  simp only [trial,pruned,choose_eq]

def checks (row : Raw) (st : GState) (d : Nat) :=
  let paid := decide (0<st.d)
  let strong := Tables.metric true row
  let spare := getF row 17 - getF row 22
  let left := levy true st d ((st.w:Int)-getF row 22)
  let right := levy true st d spare
  let jobs := Generator.Scan.Geo.jobs row
  trial row jobs (Tables.metric false row) paid (levy false st d spare) &&
  trial row jobs strong paid left &&
  (decide (left=right) || trial row jobs strong paid right) &&
  trial row jobs (Capture.fastMetric (Capture.plan row)) paid
    (2*(9-st.losses)+getF row 17-Capture.base row-st.d)

private theorem repeated (t : Int → Bool) (a b : Int) (w x : Bool) :
    (w && t a && (decide (a=b) || t b) && x)=(t a && t b && w && x) := by
  by_cases h : a=b
  · subst b
    cases w <;> cases t a <;> simp
  · simp [h,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]

theorem checks_eq (row : Raw) (st : GState) (d : Nat) : checks row st d=fourTests row st d := by
  simp only [checks,fourTests,trial_eq]
  apply repeated

#print axioms checks_eq
end Chess.Post.Check.Fast
