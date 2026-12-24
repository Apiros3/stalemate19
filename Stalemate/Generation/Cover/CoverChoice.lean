import Stalemate.Generation.Cover.CoverGeometry

namespace Chess.Generator.Cpp.Cover
open Ledger Endpoint Kind Reconstruct
noncomputable section

inductive Job
  | pin (t : Sq)
  | single (t : Sq)

def Job.foot (i : Input) : Job → Mask
  | .pin t => i.ray t
  | .single t => fun a => a=t

def Job.required (i : Input) : Job → Prop
  | .pin t => i.pins t
  | .single t => i.single t

def Job.positions (i : Input) : Job → Mask → Prop
  | .pin t, m => ∃ a, i.ray t a ∧ ∀ u, m u ↔ u=a ∨ i.shared t u
  | .single t, m => ∀ u, m u ↔ u=t

def Job.legal (i : Input) (choice : Sq → Kind) : Job → Mask → Prop
  | .pin t, m => ∃ a, i.ray t a ∧ i.align t (choice a) ∧
      ∀ u, m u ↔ u=a ∨ i.shared t u
  | .single t, m => ∀ u, m u ↔ u=t

theorem bitEq (a : Sq) : a ∈ Branch.bitOrder ↔ a ∈ squares := by
  rw [mem_squares]; cases a
  simp only [Branch.bitOrder,List.mem_flatMap,List.mem_map,files,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨v,hv,u,hu,rfl,rfl⟩; exact ⟨hu,hv⟩
  · exact fun h => ⟨_,h.2,_,h.1,rfl,rfl⟩

theorem bitOnce : Branch.bitOrder.Nodup := by decide +kernel

def jobs (i : Input) :=
  (Branch.bitOrder.filter (fun t => decide (i.pins t))).map Job.pin ++
  (Branch.bitOrder.filter (fun t => decide (i.single t))).map Job.single

def cheap (a : Sq) : Nat := min (min (defenderPrice a queen) (defenderPrice a king))
  (min (min (defenderPrice a rook) (defenderPrice a bishop))
    (min (defenderPrice a knight) (defenderPrice a pawn)))

def advance (i : Input) (a : Sq) : Int := if i.caps a then cheap a else 0
def cost (i : Input) (a : Sq) (z : Kind) : Int := defenderPrice a z - advance i a
def sumAt (m : Mask) [DecidablePred m] (w : Sq → Int) := total (fun a => if m a then w a else 0)
def removes (m d : Mask) : Mask := fun a => m a ∧ ¬d a
def attacksBy (i : Input) (m : Mask) (z : Sq → Kind) (t : Sq) :=
  ∃ a, m a ∧ i.escape t ∧ i.attack a (z a) t
/-- Hits are decidable whenever the sources have finite support. -/
def decAttacksBy (i : Input) (m : Mask) [DecidablePred m] (z : Sq → Kind)
    (bound : ∀ a, m a → a ∈ squares) : DecidablePred (attacksBy i m z) := fun t =>
  decidable_of_iff (∃ a ∈ squares, m a ∧ i.escape t ∧ i.attack a (z a) t)
    ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,bound a h.1,h⟩⟩

instance decRemoves (m d : Mask) [DecidablePred m] [DecidablePred d] :
    DecidablePred (removes m d) := fun _ => by unfold removes; infer_instance

def spend (i : Input) (m : Mask) [DecidablePred m] (z : Sq → Kind) := sumAt m fun a => cost i a (z a)

structure Op where
  hits : Mask
  delta : Int

/- Costs are relative to the amount already paid on blockers. A pin
   option uses a single slider, or a different slider plus the shared
   mandatory blocker. The disjunction is a set union, charging a shared
   slider once. -/
def allowed (i : Input) (j : Job) (op : Op) :=
  ∃ m z, ∃ d : DecidablePred m, j.legal i z m ∧ (∀ a, m a → ¬Unscreenable (z a) a i.king) ∧
    op=⟨attacksBy i m z,@spend i m d z⟩

def optional (i : Input) (op : Op) :=
  ∃ a ∈ squares, ∃ z, i.free a ∧ ¬Unscreenable z a i.king ∧
    op=⟨i.attack a z,defenderPrice a z⟩

def colourAt (q : Pos) (a : Sq) : Kind := ((q.board a).getD (black,pawn)).2

variable {q : Pos} {l : Labels} {cs : Option Bool} {s : State}
    {a b t u : Sq} {sub : List Sq} {i : Input} {z : Kind} {j : Job}

theorem nonneg (i : Input) (a : Sq) (z : Kind) : 0 ≤ cost i a z := by
  unfold cost advance cheap
  cases z <;> split <;> arith

theorem Valid.jobsRequired (v : Valid i q) (j : Job) : j ∈ jobs i ↔ j.required i := by
  cases j with
  | pin t =>
    simp [jobs,Job.required,bitEq]
    exact fun h => (v.pins t h).1
  | single t =>
    simp [jobs,Job.required,bitEq]
    exact fun h => (v.caps t h.1).1

theorem Valid.allCaps (v : Valid i q) (b : i.caps a) : ∃ j ∈ jobs i, j.foot i a := by
  -- A blocker is an enemy, so ray membership on this square is a finite test.
  have cap := v.caps _ b
  letI : Decidable (i.friends a) := .isFalse (v.enemy cap.1 cap.2.2).1
  letI : DecidablePred (fun j : Job => j.foot i a) := by
    intro j
    cases j with
    | pin t => unfold Job.foot Input.ray line; infer_instance
    | single t => exact inferInstanceAs (Decidable (a=t))
  cases List.decidableBEx (fun j : Job => j.foot i a) (jobs i) with
  | isTrue found => exact found
  | isFalse no =>
    refine ⟨.single a,(v.jobsRequired _).mpr ⟨b,?_⟩,rfl⟩
    rintro ⟨t,req,on⟩
    exact no ⟨.pin t,(v.jobsRequired _).mpr req,on⟩

theorem Valid.separate (v : Valid i q) : (jobs i).Pairwise
    (fun j k => ∀ a, j.foot i a → ¬k.foot i a) := by
  apply List.pairwise_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter _ bitOnce)
    intro t u ht hu ne a x y
    exact ne (v.raysApart (of_decide_eq_true (List.mem_filter.mp ht).2)
      (of_decide_eq_true (List.mem_filter.mp hu).2) x y)
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.Pairwise.filter _ bitOnce)
    intro t u ne a x y
    exact ne (Eq.trans (Eq.symm x) y)
  · intro j hj k hk a x y
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hj
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hk
    change a=b at y; subst a
    have solo : i.single b := of_decide_eq_true (List.mem_filter.mp hb).2
    exact solo.2 ⟨t,of_decide_eq_true (List.mem_filter.mp ht).2,x⟩

theorem Valid.option (v : Valid i q) (r : j.required i) :
    ∃ m, ∃ d : DecidablePred m, allowed i j ⟨attacksBy i m (colourAt q),@spend i m d (colourAt q)⟩ ∧
      (∀ a, m a → j.foot i a ∧ a ∈ squares ∧ Enemy q a) ∧
      (∀ a, i.caps a → j.foot i a → m a) := by
  have emits (m : Mask) [DecidablePred m] (valid : j.legal i (colourAt q) m)
      (yes : ∀ a, m a → j.foot i a ∧ a ∈ squares ∧ Enemy q a) :
      allowed i j ⟨attacksBy i m (colourAt q),spend i m (colourAt q)⟩ := by
    refine ⟨m,colourAt q,inferInstance,valid,?_,rfl⟩
    intro a ha
    obtain ⟨_,on,z,here⟩ := yes _ ha
    simp only [colourAt,here,Option.getD_some,v.king]; exact v.terminal.no_check on here
  cases j with
  | pin t =>
    obtain ⟨_,_,a,pin⟩ := v.pins _ r
    obtain ⟨ray,z,here,align⟩ := v.source pin
    let m := fun u => u=a ∨ i.shared t u
    have yes : ∀ u, m u → i.ray t u ∧ u ∈ squares ∧ Enemy q u := by
      rintro u (rfl|h)
      · exact ⟨ray,pin.1,_,here⟩
      · exact ⟨h.1,h.1.1.1,(v.caps _ h.2).2.2⟩
    exact ⟨m,inferInstance,emits m ⟨a,ray,by simpa [colourAt,here] using align,fun _ => Iff.rfl⟩ yes,
      yes,fun _ cap ray => .inr ⟨ray,cap⟩⟩
  | single t =>
    have cap : i.caps t := (show i.single t from r).1
    obtain ⟨on,_,occupant⟩ := v.caps _ cap
    let m := fun u => u=t
    have yes : ∀ u, m u → u=t ∧ u ∈ squares ∧ Enemy q u := by
      intro u eq; change u=t at eq; subst u; exact ⟨rfl,on,occupant⟩
    exact ⟨m,inferInstance,emits m (fun _ => Iff.rfl) yes,yes,fun _ _ h => h⟩

#print axioms Valid.option
#print axioms Valid.separate
end
end Chess.Generator.Cpp.Cover
