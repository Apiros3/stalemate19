import CoverExtra
namespace Chess.Generator.Cpp.Cover
open Ledger Endpoint Kind Reconstruct
noncomputable section
open scoped Classical

/- A concrete finite option pool. For a pin group, select one source
square, its slider type and (if present) the shared blocker's type.
For a one-square group the second type is ignored. -/
def supports (i : Input) (j : Job) (a : Sq) : Mask :=
  match j with
  | .pin t => fun u => u=a ∨ i.shared t u
  | .single _ => fun u => u=a

def kinds : List Kind := [queen,rook,bishop,knight,king,pawn]
def propose (i : Input) (j : Job) (a : Sq) (z y : Kind) : Op :=
  let men := fun u => if u=a then z else y
  let pieces := supports i j a
  ⟨attacksBy i pieces men,spend i pieces men⟩

def allOptions (i : Input) (j : Job) :=
  squares.flatMap fun a => kinds.flatMap fun z => kinds.map (propose i j a z)

def choices (i : Input) (j : Job) (b : Int) :=
  (allOptions i j).filter fun op => decide (allowed i j op ∧ op.delta≤b)

variable {q : Pos} {l : Labels} {cs : Option Bool} {s : State}
    {a t : Sq} {sub : List Sq} {i : Input} {js : List Job}
    {m : Mask} {b : Int} {j : Job} {op : Op}

theorem propose_mem (i : Input) (j : Job) (ha : a ∈ squares) (z y : Kind) :
    propose i j a z y ∈ allOptions i j := by
  have mem (k : Kind) : k ∈ kinds := by cases k <;> decide
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨z,mem _,List.mem_map.mpr ⟨y,mem _,rfl⟩⟩⟩

theorem agree (i : Input) (m : Mask) (x y : Sq → Kind)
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
    (fit : op.delta≤b) : op ∈ choices i j b := by
  refine List.mem_filter.mpr ⟨?_,decide_eq_true ⟨legal,fit⟩⟩
  obtain ⟨mask,z,pick,_,rfl⟩ := legal
  cases j with
  | single t =>
    have cap := (show i.single t from r).1
    have eq : mask=supports i (.single t) t := funext (fun u => propext (pick u))
    subst mask
    have a := propose_mem i (.single t) (v.caps _ cap).1 (z t) pawn
    unfold propose at a
    rw [agree _ _ _ z (by intro u hu; change u=t at hu; subst u; simp)] at a
    exact a
  | pin t =>
    obtain ⟨a,ray,_,which⟩ := pick
    have eq : mask=supports i (.pin t) a := funext (fun u => propext (which u))
    subst mask
    have other : ∃ y, ∀ u, i.shared t u → z u=y := by
      by_cases yes : ∃ u, i.shared t u
      · obtain ⟨u,hu⟩ := yes
        exact ⟨z u,fun _ e => congrArg z (v.sharedOnce e hu)⟩
      · exact ⟨pawn,fun u e => (yes ⟨u,e⟩).elim⟩
    obtain ⟨y,compat⟩ := other
    have member := propose_mem i (.pin t) ray.1.1 (z a) y
    unfold propose at member
    have sound : ∀ u, supports i (.pin t) a u → (if u=a then z a else y)=z u := by
      intro u hu
      by_cases same : u=a
      · simp [same]
      · exact (if_neg same).trans (compat u (Or.resolve_left hu same)).symm
    rw [agree _ _ _ z sound] at member
    exact member

private theorem minimum {xs : List Op} (ex : ∃ x, x ∈ xs) :
    ∃ c : Int, (∀ y ∈ xs, c ≤ y.delta) ∧ ∃ y ∈ xs, c=y.delta := by
  induction xs with
  | nil => simp at ex
  | cons x xs ih =>
    by_cases more : ∃ y, y ∈ xs
    · obtain ⟨c,min,y,mem,eq⟩ := ih more
      by_cases cheap : x.delta ≤ c
      · refine ⟨x.delta,?_,_,List.mem_cons_self,rfl⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl|tail
        · exact Int.le_refl _
        · exact Int.le_trans cheap (min _ tail)
      · refine ⟨c,?_,y,List.mem_cons_of_mem x mem,eq⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl|tail
        · omega
        · exact min _ tail
    · refine ⟨x.delta,?_,_,List.mem_cons_self,rfl⟩
      intro a ha
      have same := (List.mem_cons.mp ha).resolve_right (fun e => more ⟨a,e⟩)
      rw [same]; omega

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
    have all : ∀ x, allowed i j x → x.delta ≤ d → x ∈ choices i j d :=
      fun _ a e => v.enumerated req a e
    obtain ⟨y,hy,better⟩ := pruneDominates (all x legal (by omega))
    obtain ⟨c,low,chosen⟩ := minimum ⟨y,hy⟩
    have paid := low _ hy
    have dom := better.1
    have later := (List.Sublist.cons j (List.Sublist.refl js)).trans sub
    obtain ⟨gs,r,mask,constructed⟩ := ih later (d:=d-c) (by omega)
    let g : Group := ⟨prune (choices i j d),c⟩
    have step : Compiled i j d g := pruned all rfl low chosen
    exact ⟨_,_,_,.add rfl step (by change c≤d; omega) constructed⟩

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
