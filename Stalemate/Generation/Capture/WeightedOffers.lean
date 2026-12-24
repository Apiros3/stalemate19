import Stalemate.Generation.Capture.CapPipeline
import Stalemate.Generation.Scan.ScanGeometry

/-! Executable weighted choices for the strong, light and capture filters.
    The lists retain identity tags separately from the opening-credit bits.
    Each pin includes its shared blocker precisely once. -/
namespace Chess.Post.Check
open Ledger Endpoint Kind Cpp Generator.Cpp Generator.Cpp.Cover
open scoped Chess.Generator.Scan.Geo Chess.Generator.Scan

structure Offer where
  men : List Tag
  level : Nat
  hits : Sq → Bool
  fee : Int

def Linked (g : Offer) (x : Bid) :=
  (∀ a, a ∈ g.men ↔ x.flags.men a) ∧
  (∀ k, g.level ≤ k ↔ ∀ n, x.flags.level n → n≤k) ∧
  (∀ t, g.hits t=true ↔ x.hits t) ∧ g.fee=x.fee

def debit (row : Raw) (f : Metric) (a : Sq) :=
  if (Match.input row).caps a ∧ a.2<6 then f.claim else 0

theorem debit_eq (row : Raw) (f : Metric) : debit row f = f.advance (Match.input row) := by
  funext a
  unfold debit Metric.advance
  congr 1

def empty : Offer := ⟨[],0,fun _ => false,0⟩

def enter (row : Raw) (f : Metric) (a : Sq) (z : Kind) (tag : Tag) (rest : Offer) : Offer :=
  ⟨tag::rest.men,max (f.grade a z tag) rest.level,
    fun t => decide ((Match.input row).escape t ∧ (Match.input row).attack a z t) || rest.hits t,
    (f.cost a z tag:Int)-debit row f a+rest.fee⟩

def submit (row : Raw) (f : Metric) (z : Sq → Kind) (tag : Sq → Tag) : List Sq → Offer
  | [] => empty
  | a::xs => enter row f a (z a) (tag a) (submit row f z tag xs)

variable {row : Raw} {f : Metric} {p : Mask} {xs : List Sq}
  {z : Sq → Kind} {tag : Sq → Tag} {j : Job} {x : Bid} {a : Sq} {k : Kind} {u : Tag}

theorem men (row : Raw) (f : Metric) (z : Sq → Kind) (tag : Sq → Tag) (xs : List Sq)
    (m : Tag) : m ∈ (submit row f z tag xs).men ↔ ∃ a∈xs, tag a=m := by
  induction xs with
  | nil => simp [submit,empty]
  | cons a xs ih =>
    rw [submit,enter,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨b,hb,eq⟩)
      · exact ⟨_,List.mem_cons_self,rfl⟩
      · exact ⟨_,List.mem_cons_of_mem _ hb,eq⟩
    · rintro ⟨b,hb,eq⟩
      rcases List.mem_cons.mp hb with rfl|later
      · exact .inl eq.symm
      · exact .inr ⟨_,later,eq⟩

theorem level (row : Raw) (f : Metric) (z : Sq → Kind) (tag : Sq → Tag) (xs : List Sq)
    (v : Nat) : (submit row f z tag xs).level ≤ v ↔ ∀ a∈xs, f.grade a (z a) (tag a)≤v := by
  induction xs with
  | nil => simp [submit,empty]
  | cons a xs ih => simp [submit,enter,Nat.max_le,ih]

theorem hits (row : Raw) (f : Metric) (z : Sq → Kind) (tag : Sq → Tag) (xs : List Sq)
    (t : Sq) : (submit row f z tag xs).hits t=true ↔
      ∃ a ∈ xs, (Match.input row).escape t ∧ (Match.input row).attack a (z a) t := by
  induction xs with
  | nil => simp [submit,empty]
  | cons a xs ih => simp [submit,enter,ih]

theorem fee_eq (row : Raw) (f : Metric) (z : Sq → Kind) (tag : Sq → Tag) (xs : List Sq) :
    (submit row f z tag xs).fee =
      (xs.map fun a => f.net (Match.input row) a (z a) (tag a)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [submit,enter,List.map_cons,List.sum_cons,ih,Metric.net,debit_eq]

theorem from_mask [DecidablePred p] {m : Sq → Bool} (h : ∀ a, m a=true ↔ p a)
    (valid : truthful f (Match.input row) p z tag) :
    Linked (submit row f z tag (squares.filter m)) (f.emit (Match.input row) p z tag
      (fun a ha => (valid.1 a ha).1)) := by
  have key (a : Sq) : a ∈ squares.filter m ↔ p a := by
    rw [List.mem_filter,h]
    exact and_iff_right_of_imp (fun ha => (valid.1 a ha).1)
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    simp only [men,key,Metric.emit]
  · intro v
    simp only [level,key,Metric.emit]
    constructor
    · rintro g _ ⟨a,ha,rfl⟩
      exact g a ha
    · intro g a ha
      exact g _ ⟨a,ha,rfl⟩
  · intro t
    simp only [hits,key,Metric.emit,attacksBy]
  · rw [fee_eq]
    simp only [Metric.emit,sumAt,Ledger.total]
    generalize squares = ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      by_cases chosen : p y
      · simp [chosen,ih,(h y).mpr chosen]
      · have no : m y=false := Bool.eq_false_iff.mpr (mt (h y).mp chosen)
        simp [no,chosen,ih]

local instance canTell (a : Sq) (z : Kind) (u : Tag) : Decidable (authentic a z u) := by
  cases u <;> simp only [authentic] <;> infer_instance

def tags : List Tag := none::origins.map some

def eligible (row : Raw) (f : Metric) (a : Sq) (z : Kind) (u : Tag) :=
  decide (authentic a z u ∧ ¬Unscreenable z a (Match.input row).king ∧
    (u=none → f.promo≤f.cost a z u))

def pool (row : Raw) (f : Metric) (allow : Sq → Kind → Tag → Bool) : List Sq → List Offer
  | [] => [empty]
  | a::xs =>
    let tail := pool row f allow xs
    Cover.kinds.flatMap fun kind =>
      tags.flatMap fun u =>
        if eligible row f a kind u && allow a kind u then
          (tail.filter fun v => decide (u ∉ v.men)).map (enter row f a kind u)
        else []

theorem listed {allow : Sq → Kind → Tag → Bool}
    (valid : truthful f (Match.input row) p z tag)
    (cond : ∀ a, p a → allow a (z a) (tag a)=true)
    (dom : ∀ a∈xs, p a) (unique : xs.Nodup) :
    submit row f z tag xs ∈ pool row f allow xs := by
  induction xs with
  | nil => exact List.mem_cons_self
  | cons a xs ih =>
    have ha := dom a List.mem_cons_self
    obtain ⟨_,auth,noCheck,promo⟩ := valid.1 _ ha
    have tail : ∀ x∈xs, p x := fun _ m => dom _ (List.mem_cons_of_mem _ m)
    obtain ⟨apart,once⟩ := List.nodup_cons.mp unique
    have kind : z a∈Cover.kinds := by cases z a <;> decide
    have ident : tag a ∈ tags := by
      cases e : tag a with
      | none => exact List.mem_cons_self
      | some o =>
        rw [e] at auth
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,auth.1,rfl⟩)
    have distinct : tag a ∉ (submit row f z tag xs).men := by
      rw [men]
      rintro ⟨b,hb,same⟩
      exact apart ((valid.2 b a (tail _ hb) ha same) ▸ hb)
    rw [pool]
    refine List.mem_flatMap.mpr ⟨_,kind,List.mem_flatMap.mpr ⟨_,ident,?_⟩⟩
    have hit : eligible row f a (z a) (tag a)=true := decide_eq_true ⟨auth,noCheck,promo⟩
    rw [if_pos (Bool.and_eq_true_iff.mpr ⟨hit,cond _ ha⟩)]
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨ih tail once,decide_eq_true distinct⟩,rfl⟩

theorem enumerate [DecidablePred p] {allow : Sq → Kind → Tag → Bool} {m : Sq → Bool}
    (h : ∀ a, m a=true ↔ p a) (valid : truthful f (Match.input row) p z tag)
    (cond : ∀ a, p a → allow a (z a) (tag a)=true) :
    ∃ g ∈ pool row f allow (squares.filter m), Linked g (f.emit (Match.input row) p z tag
      (fun a ha => (valid.1 a ha).1)) :=
  ⟨_,listed valid cond (fun a mem => (h a).mp (List.mem_filter.mp mem).2)
    (List.Pairwise.filter _ squares_once),from_mask h valid⟩

def required (row : Raw) (f : Metric) : Job → List Offer
  | .single t => pool row f (fun _ _ _ => true) (squares.filter fun u => decide (u=t))
  | .pin t => squares.flatMap fun a =>
    if (Match.input row).ray t a then
      pool row f (fun u z _ => decide (u=a → (Match.input row).align t z))
        (squares.filter (fun u => decide (u=a ∨ (Match.input row).shared t u)))
    else []

def extras (row : Raw) (f : Metric) :=
  squares.flatMap fun a =>
    if (Match.input row).free a then
      pool row f (fun u z tag => decide (f.low u ≤ f.cost u z tag))
        (squares.filter fun u => decide (u=a))
    else []

theorem required_hit (h : raw f (Match.input row) j x) : ∃ g ∈ required row f j, Linked g x := by
  obtain ⟨m,d,z,tag,_,legal,ok,rfl⟩ := h
  letI := d
  cases j with
  | single t =>
    simp only [required]
    apply enumerate _ ok (fun _ _ => rfl)
    exact fun a => decide_eq_true_iff.trans (legal a).symm
  | pin t =>
    obtain ⟨a,ray,align,mask⟩ := legal
    simp only [required]
    have w := enumerate (allow:=fun u z _ => decide (u=a → (Match.input row).align t z))
      (m:=fun u => decide (u=a ∨ (Match.input row).shared t u))
      (fun u => decide_eq_true_iff.trans (mask u).symm) ok
      (fun u _ => decide_eq_true (by intro eq; rw [eq]; exact align))
    obtain ⟨g,mem,hit⟩ := w
    exact ⟨g,List.mem_flatMap.mpr ⟨_,ray.1.1,by rw [if_pos ray]; exact mem⟩,hit⟩

theorem extra_hit (h : extra f (Match.input row) x) : ∃ g ∈ extras row f, Linked g x := by
  obtain ⟨a,z,tag,_,free,ok,low,rfl⟩ := h
  obtain ⟨g,mem,hit⟩ := enumerate
    (allow:=fun u z t => decide (f.low u ≤ f.cost u z t)) (m:=fun u => decide (u=a))
    (fun _ => decide_eq_true_iff) ok (by intro u hu; subst u; exact decide_eq_true low)
  refine ⟨g,List.mem_flatMap.mpr ⟨_,(ok.1 _ rfl).1,?_⟩,hit⟩
  rw [if_pos free]
  exact mem

#print axioms required_hit
#print axioms extra_hit
end Chess.Post.Check
