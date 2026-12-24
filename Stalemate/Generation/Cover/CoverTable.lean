import Stalemate.Generation.Cover.CoverExtra
namespace Chess.Generator.Cpp.Cover
open Ledger Endpoint Kind Reconstruct
noncomputable section

/- A concrete finite option pool. For a pin group, select one source
square, its slider type and (if present) the shared blocker's type.
For a one-square group the second type is ignored. -/
def supports (i : Input) (j : Job) (a : Sq) : Mask :=
  match j with
  | .pin t => fun u => u=a ∨ i.shared t u
  | .single _ => fun u => u=a

instance decSupports (i : Input) (j : Job) (a : Sq) : DecidablePred (supports i j a) :=
  fun _ => by cases j <;> simp only [supports] <;> infer_instance

instance decSomeShared (i : Input) (t : Sq) : Decidable (∃ u, i.shared t u) :=
  decidable_of_iff (∃ u ∈ squares, i.shared t u)
    ⟨fun ⟨u,_,h⟩ => ⟨u,h⟩,fun ⟨u,h⟩ => ⟨u,h.1.1.1,h⟩⟩

theorem supports_bound {i : Input} {j : Job} {a u : Sq} (h : supports i j a u) :
    u ∈ a::squares := by
  cases j with
  | single _ => exact List.mem_cons.mpr (.inl h)
  | pin _ =>
    rcases h with e|h
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons.mpr (.inr h.1.1.1)

def kinds : List Kind := [queen,rook,bishop,knight,king,pawn]
def propose (i : Input) (j : Job) (a : Sq) (z y : Kind) : Op :=
  let men := fun u => if u=a then z else y
  let pieces := supports i j a
  ⟨attacksBy i pieces men,spend i pieces men⟩

def proposal (i : Input) (j : Job) (a : Sq) (z y : Kind) : Candidate :=
  let c := fun u => if u=a then z else y
  let m := supports i j a
  ⟨propose i j a z y,fun t =>
    decidable_of_iff (∃ u ∈ a::squares, m u ∧ i.escape t ∧ i.attack u (c u) t)
      ⟨fun ⟨u,_,h⟩ => ⟨u,h⟩,fun ⟨u,h⟩ => ⟨u,supports_bound h.1,h⟩⟩,
    fun _ ⟨_,_,e,_⟩ => e.1⟩

def sourceOK (i : Input) (a : Sq) (z : Kind) : Job → Prop
  | .pin t => i.ray t a ∧ i.align t z
  | .single t => a=t

instance (i : Input) (a : Sq) (z : Kind) (j : Job) : Decidable (sourceOK i a z j) := by
  cases j <;> unfold sourceOK <;> infer_instance

/-- Test the explicit witnesses to legality, avoiding a decision over
    arbitrary masks and piece assignments. -/
def allOptions (i : Input) (j : Job) : List Candidate :=
  squares.flatMap fun a => kinds.flatMap fun z => kinds.flatMap fun y =>
    if sourceOK i a z j ∧ ∀ u ∈ a::squares, supports i j a u →
        ¬Unscreenable (if u=a then z else y) u i.king
    then [proposal i j a z y] else []

def choices (i : Input) (j : Job) (b : Int) :=
  (allOptions i j).filter fun c => decide (c.op.delta≤b)

variable {q : Pos} {l : Labels} {cs : Option Bool} {s : State}
    {a t : Sq} {sub : List Sq} {i : Input} {js : List Job}
    {m : Mask} {b : Int} {j : Job} {op : Op}

theorem choices_allowed {c : Candidate} (mem : c ∈ choices i j b) :
    allowed i j c.op ∧ c.op.delta ≤ b := by
  obtain ⟨raw,fit⟩ := List.mem_filter.mp mem
  refine ⟨?_,of_decide_eq_true fit⟩
  obtain ⟨a,_,rest⟩ := List.mem_flatMap.mp raw
  obtain ⟨z,_,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨y,_,last⟩ := List.mem_flatMap.mp rest
  split at last
  · next ok =>
    obtain rfl := List.mem_singleton.mp last
    refine ⟨supports i j a,fun u => if u=a then z else y,inferInstance,?_,
      fun u h => ok.2 u (supports_bound h) h,rfl⟩
    cases j with
    | pin t =>
      obtain ⟨ray,align⟩ := ok.1
      exact ⟨a,ray,by simpa using align,fun _ => Iff.rfl⟩
    | single t =>
      have e : a=t := ok.1
      subst a; exact fun _ => Iff.rfl
  · contradiction

theorem agree (i : Input) (m : Mask) [DecidablePred m] (x y : Sq → Kind)
    (same : ∀ u, m u → x u=y u) :
    (⟨attacksBy i m x,spend i m x⟩ : Op) = ⟨attacksBy i m y,spend i m y⟩ := by
  congr 1
  · funext t; apply propext; constructor
    · rintro ⟨u,h,escape,step⟩; exact ⟨u,h,escape,by rw [←same u h]; exact step⟩
    · rintro ⟨u,h,escape,step⟩; exact ⟨u,h,escape,by rw [same u h]; exact step⟩
  · unfold spend sumAt; congr 1; funext u
    by_cases h : m u
    · simp [h,same u h]
    · simp [h]

theorem Valid.enumerated (v : Valid i q) (r : j.required i) (legal : allowed i j op)
    (fit : op.delta≤b) : ∃ c ∈ choices i j b, c.op=op := by
  obtain ⟨mask,z,d,pick,ok,rfl⟩ := legal
  have mem (k : Kind) : k ∈ kinds := by cases k <;> decide
  have emit (a : Sq) (y : Kind) (on : a ∈ squares) (good : sourceOK i a (z a) j)
      (eq : mask=supports i j a)
      (same : ∀ u, mask u → (if u=a then z a else y)=z u) :
      ∃ c ∈ choices i j b, c.op = ⟨attacksBy i mask z,@spend i mask d z⟩ := by
    subst mask
    obtain rfl := Subsingleton.elim (decSupports i j a) d
    have iden : (proposal i j a (z a) y).op =
        ⟨attacksBy i (supports i j a) z,spend i (supports i j a) z⟩ :=
      agree _ _ _ _ same
    refine ⟨_,List.mem_filter.mpr ⟨?_,decide_eq_true (by rw [iden]; exact fit)⟩,iden⟩
    refine List.mem_flatMap.mpr ⟨a,on,List.mem_flatMap.mpr ⟨z a,mem _,
      List.mem_flatMap.mpr ⟨y,mem _,?_⟩⟩⟩
    rw [if_pos (And.intro good (by intro u _ h; rw [same _ h]; exact ok _ h))]
    exact List.mem_cons_self
  cases j with
  | single t =>
    have cap := (show i.single t from r).1
    refine emit t pawn (v.caps _ cap).1 rfl (funext fun u => propext (pick u)) ?_
    intro u hu; rw [if_pos ((pick u).mp hu),(pick u).mp hu]
  | pin t =>
    obtain ⟨a,ray,align,which⟩ := pick
    have other : ∃ y, ∀ u, i.shared t u → z u=y := by
      by_cases yes : ∃ u, i.shared t u
      · obtain ⟨u,hu⟩ := yes
        exact ⟨z u,fun _ e => congrArg z (v.sharedOnce e hu)⟩
      · exact ⟨pawn,fun u e => (yes ⟨u,e⟩).elim⟩
    obtain ⟨y,compat⟩ := other
    refine emit a y ray.1.1 ⟨ray,align⟩ (funext fun u => propext (which u)) ?_
    intro u hu
    by_cases same : u=a
    · simp [same]
    · exact (if_neg same).trans (compat u (((which u).mp hu).resolve_left same)).symm

private theorem minimum {xs : List Candidate} (ex : ∃ x, x ∈ xs) :
    ∃ c : Int, (∀ y ∈ xs, c ≤ y.op.delta) ∧ ∃ y ∈ xs, c=y.op.delta := by
  induction xs with
  | nil => simp at ex
  | cons x xs ih =>
    have more : (∃ y, y ∈ xs) ∨ ¬ (∃ y, y ∈ xs) := by
      cases xs with
      | nil => exact .inr (by simp)
      | cons y ys => exact .inl ⟨y,List.mem_cons_self⟩
    rcases more with more|more
    · obtain ⟨c,min,y,mem,eq⟩ := ih more
      by_cases cheap : x.op.delta ≤ c
      · refine ⟨x.op.delta,?_,_,List.mem_cons_self,rfl⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl|tail
        · exact Int.le_refl _
        · exact Int.le_trans cheap (min _ tail)
      · refine ⟨c,?_,y,List.mem_cons_of_mem x mem,eq⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl|tail
        · arith
        · exact min _ tail
    · refine ⟨x.op.delta,?_,_,List.mem_cons_self,rfl⟩
      intro a ha
      have same := (List.mem_cons.mp ha).resolve_right (fun e => more ⟨a,e⟩)
      rw [same]; arith

inductive Constructed (i : Input) : List Job → Int → List Group → Int → Mask → Prop where
  | nil (b : Int) : Constructed i [] b [] b (fun _ => False)
  | add {j : Job} {js : List Job} {g : Group} {gs : List Group} {b c : Int} {rest : Mask}
      (exactTable : g.entries=prune (choices i j b))
      (legal : Compiled i j b g) (ok : g.floor≤b)
      (tail : Constructed i js (b-g.floor) gs c rest) :
      Constructed i (j::js) b (g.push gs) c (fun t => g.common t ∨ rest t)

theorem Constructed.layout {gs : List Group} {c : Int} {rest : Mask}
    (h : Constructed i js b gs c rest) : Layout i js b gs c rest := by
  induction h with
  | nil => exact .nil _
  | add _ legal _ _ ih => exact .add legal ih

theorem Search.construct (v : Valid i q) (h : Search i js m b) (sub : js.Sublist (jobs i))
    {d : Int} (enough : b≤d) : ∃ gs c rest, Constructed i js d gs c rest := by
  induction h generalizing d with
  | extras => exact ⟨_,_,_,.nil _⟩
  | @group m b j js x legal _ fits tail ih =>
    have req := (v.jobsRequired j).mp (sub.subset List.mem_cons_self)
    have all : ∀ x, allowed i j x → x.delta ≤ d → ∃ y ∈ choices i j d, y.op=x :=
      fun _ a e => v.enumerated req a e
    obtain ⟨z,hz,rfl⟩ := all x legal (Int.le_trans fits enough)
    obtain ⟨y,hy,better⟩ := pruneDominates hz
    obtain ⟨c,low,chosen⟩ := minimum ⟨y,hy⟩
    have paid := low _ hy
    have dom := better.1
    have later := (List.Sublist.cons j (List.Sublist.refl js)).trans sub
    obtain ⟨gs,r,mask,constructed⟩ := ih later (d:=d-c) (Int.sub_le_sub enough (Int.le_trans paid dom))
    let g : Group := ⟨prune (choices i j d),c⟩
    have step : Compiled i j d g := pruned all rfl low chosen
    exact ⟨_,_,_,.add rfl step (Int.le_trans paid (Int.le_trans dom (Int.le_trans fits enough))) constructed⟩

def run (i : Input) (budget : Int) :=
  let paid := budget-total (advance i)
  0≤paid ∧ ∃ gs c common, Constructed i (jobs i) paid gs c common ∧
    0≤c ∧ Fast i gs (removes (removes i.escape common) (noCharge i)) c

theorem fromPlansFast {p : Pos} {ms : List Move} (h : ThroughPlans q l cs s sub)
    (tr : Trace 5 p birth ms q l) (first : p=start ∨ p=darkStart) (length : ms.length ≤ 18) :
    run (input (q.royal white) s sub) (9-(drops true (signature q l):Int)) := by
  have initial := fromPlans h tr first length
  obtain ⟨gs,c,common,table⟩ := initial.2.construct (atCall h) (List.Sublist.refl _) (Int.le_refl _)
  exact ⟨initial.1,gs,c,common,table,fundedLayout initial table.layout⟩

#print axioms fromPlansFast
end
end Chess.Generator.Cpp.Cover
