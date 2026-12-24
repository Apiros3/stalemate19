import Stalemate.Constructive.Lists
import Stalemate.Generation.Cover.MatchFast
import Stalemate.Search.Reserve.ReserveFast
/-! Fast re-evaluation of the checked finite matching procedure. -/
attribute [local simp high] List.finite_filter_eq_nil_iff
namespace Chess.Post.Match.Scan.Fast
open Ledger Kind Cpp Cpp.Survivor Endpoint Generator.Cpp Reconstruct
open scoped Chess.Generator.Scan.Geo Chess.Generator.Scan Chess.Post.Match.Scan
set_option maxHeartbeats 950000
set_option maxRecDepth 19000

@[noinline] def oneTable (cs : Option Bool) (walls : Victim.Exec.Box Bool) :=
  Victim.Exec.Fast.paths cs (fun _ => walls.run)

def shortRates (r : Raw) :=
  let tg := (Victim.Exec.cache (rowTargets r)).run
  let walls := Victim.Exec.cache (Victim.stationary tg (getF r 17))
  oneTable (modeOf r) walls

theorem shortRates_eq (r : Raw) : shortRates r=rates r := by
  simp only [shortRates,oneTable,Victim.Exec.Fast.paths_eq,Victim.Exec.cache_eq,rates]

/-! Materialise each varying mask once, keeping access to all off-board
    inputs for the unconditional equality proof. -/
structure Field where
  king : Sq
  pins : List Sq
  caps : List Sq
  friends : Sq → Bool
  obs : Sq → Bool
  pawns : List Sq

open Victim.Exec

@[noinline] def cachedObs (f : Box Bool) (c : List Sq) (k : Sq) :=
  cache fun s => decide ((f.run s=true ∨ s ∈ c) ∧ s ≠ k)

def occupants (r : Raw) :=
  origins.filterMap fun o => (rowTargets r o).map silhouette

theorem occupants_eq (r : Raw) (s : Sq) (b : Bool) :
    (s,b) ∈ occupants r ↔ ∃ o∈origins, (rowTargets r o).map silhouette=some (s,b) := by
  simp only [occupants,List.mem_filterMap]

def occupied (ps : List (Sq × Bool)) (s : Sq) :=
  decide ((s,true)∈ps ∨ (s,false)∈ps)

theorem occupied_eq (r : Raw) (s : Sq) : occupied (occupants r) s=true ↔ (input r).friends s := by
  simp only [occupied,decide_eq_true_eq,occupants_eq]
  constructor
  · rintro (⟨o,u,h⟩|⟨o,u,h⟩)
    · exact ⟨o,u,true,h⟩
    · exact ⟨o,u,false,h⟩
  · rintro ⟨o,u,(_|_),h⟩
    · exact .inr ⟨o,u,h⟩
    · exact .inl ⟨o,u,h⟩

def field (r : Raw) : Field :=
  let k := kingSeat r
  let c := blockList r
  let ps := occupants r
  let f := cache (occupied ps)
  let obs := cachedObs f c k
  ⟨k,pinList r,c,f.run,obs.run,squares.filter (fun s => decide ((s,true)∈ps))⟩

theorem field_obs (r : Raw) : (field r).obs=(input r).obs := by
  rw [←Generator.Scan.Geo.obs_eq]
  simp only [field,cachedObs,cache_eq]
  funext t
  apply Bool.eq_iff_iff.mpr
  simp only [Generator.Scan.Geo.obs,decide_eq_true_eq,occupied_eq]
  rfl

theorem field_friends (r : Raw) (x : Sq) :
    (field r).friends x=true ↔ (input r).friends x := by
  simp only [field,cache_eq,occupied_eq]

def Field.jobs (f : Field) :=
  ((Branch.bitOrder.filter (fun t => decide (t ∈ f.caps))).map Request.block ++
    (Branch.bitOrder.filter (fun t => decide (t ∈ f.pins))).map Request.pin) ++
    (Branch.bitOrder.filter (fun t =>
      decide (t ∈ squares ∧ t ≠ f.king ∧ Near f.king t ∧ ¬f.friends t=true))).map Request.escape

theorem jobs_eq (r : Raw) : (field r).jobs=tasks r := by
  unfold Field.jobs tasks
  congr 2
  apply List.filter_congr
  intro t _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,field_friends]
  rfl

def Field.ray (f : Field) (s x : Sq) :=
  decide ((x.1<8 ∧ x.2<8 ∧ between x f.king s=true) ∧ ¬f.friends x=true ∧
    ∀ u ∈ squares, between x f.king u=true → between u f.king s=true → f.obs u=false)

theorem ray_eq (r : Raw) (s x : Sq) :
    (field r).ray s x=true ↔ (input r).ray s x := by
  simp only [Field.ray,decide_eq_true_eq,field_friends,field_obs]
  simp only [Cover.Input.ray,line,mem_squares,and_assoc]
  rfl

def Field.canPin (f : Field) (s : Sq) :=
  decide ((∀ u ∈ squares, between f.king s u=true → f.obs u=false) ∧
    ∃ x ∈ squares, f.ray s x=true)

theorem canPin_eq (r : Raw) (s : Sq) : (field r).canPin s=true ↔ possible (input r) s := by
  simp only [Field.canPin,decide_eq_true_eq,ray_eq,field_obs,possible]
  exact and_congr_right (fun _ => ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,h.1.1,h⟩⟩)

def Field.banned (f : Field) (x : Sq) :=
  decide (∃ s ∈ f.pawns, x.2=s.2+1 ∧ one s.1 x.1=true ∧
    (¬f.canPin s=true ∨ (diag f.king s=true ∧ diag f.king x=true)))

theorem banned_eq (r : Raw) (x : Sq) : (field r).banned x=banned r x := by
  apply Bool.eq_iff_iff.mpr
  simp only [Field.banned,banned,decide_eq_true_eq,canPin_eq]
  simp only [field,List.mem_filter,decide_eq_true_eq,occupants_eq,and_assoc]
  rfl

def Field.space (f : Field) (x : Sq) :=
  decide (¬f.friends x=true ∧ f.banned x ≠ true ∧
    ¬ ∃ v ∈ f.pins, between v f.king x=true)

theorem space_eq (r : Raw) : (field r).space=space r := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [Field.space,space,decide_eq_true_eq,field_friends,banned_eq,Hidden]
  rfl

def Field.priced (f : Field) (places : List Sq) : Request → Bool
  | .block x => decide (x.2<6)
  | .pin y => decide (∀ x ∈ places, f.ray y x=true → x ∉ f.caps ∧ x.2<6)
  | .escape _ => false

theorem priced_eq (r : Raw) :
    (field r).priced (squares.filter (space r))=priced r := by
  funext t
  cases t with
  | block => rfl
  | escape => rfl
  | pin y =>
    apply Bool.eq_iff_iff.mpr
    simp only [Field.priced,priced,decide_eq_true_eq,ray,List.mem_filter,Bool.and_eq_true,ray_eq]
    exact ⟨fun h x hx ⟨hr,hs⟩ => h x ⟨hx,hs⟩ hr,fun h x ⟨hx,hs⟩ hr => h x hx ⟨hr,hs⟩⟩

def Field.recognizes (f : Field) (x : Sq) (z : Kind) : Request → Bool
  | .block y => decide (x=y)
  | .pin y => (decide (z=queen) || (if diag f.king y then decide (z=bishop) else decide (z=rook))) && f.ray y x
  | .escape t => attacks (maskBoard f.obs) black z x t

theorem recognize_eq (r : Raw) (x : Sq) (z : Kind) :
    (field r).recognizes x z=recognizes r x z := by
  funext t
  cases t with
  | block => rfl
  | escape => simp [Field.recognizes,recognizes,field_obs,Cover.Input.attack,decide_eq_true_eq]
  | pin y =>
    apply Bool.eq_iff_iff.mpr
    simp only [Field.recognizes,recognizes,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      Cover.Input.align,ray_eq]
    change ((_ ∨ (if diag (input r).king y then _ else _)=true) ∧ _ ) ↔ _
    split <;> simp

structure Part where
  hits : List Request
  cost : Nat

structure Kinds (α : Type) where
  p : α
  n : α
  b : α
  r : α
  q : α
  k : α

@[noinline] def byKind {α : Type} (f : Kind → α) : Kinds α :=
  ⟨f pawn, f knight, f bishop, f rook, f queen, f king⟩

def Kinds.run {α : Type} (v : Kinds α) : Kind → α
  | .pawn => v.p
  | .rook => v.r
  | .knight => v.n
  | .bishop => v.b
  | .queen => v.q
  | .king => v.k

theorem byKind_eq {α : Type} (f : Kind → α) : (byKind f).run=f := by
  funext z
  cases z <;> rfl

def part (f : Field) (ts costly : List Request) (x : Sq) (z : Kind) :=
  let hs := ts.filter (f.recognizes x z)
  let cost := if hs.isEmpty then 0 else due costly (ts.filter fun t => decide (t∉hs))
  Part.mk hs cost

def produce (r : Raw) (d : Deaths.Table) (vs : List (Option Sq))
    (w z b : Nat) (x : Sq) (v : Kind → Part) (k : Kind) (o : Tag) : List Entry :=
  let p := v k
  if p.hits.isEmpty || moves x k o+p.cost > b then [] else
    (payable r d vs w z b x k o).map fun a => ⟨a,p.hits⟩

theorem produce_eq (r : Raw) (d : Deaths.Table) (vs : List (Option Sq))
    (w z b : Nat) (x : Sq) (ts costly : List Request) (k : Kind) (o : Tag) :
    produce r d vs w z b x (part (field r) ts costly x) k o =
    (recognized r ts x k (payable r d vs w z b x k o)).filter (cheap costly ts b) := by
  generalize hps : payable r d vs w z b x k o=ps
  have hm (p : Pay) (hp : p ∈ ps) : p.moves=moves x k o := by
    rw [←hps] at hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
    rfl
  simp only [produce,hps,part,recognize_eq,recognized]
  cases ps with
  | nil => simp
  | cons p ps =>
    simp only [List.isEmpty_cons,Bool.false_eq_true,if_false]
    generalize ts.filter (recognizes r x k)=hs
    cases hs with
    | nil =>
      simp [cheap]
    | cons j hs =>
      have eq (a : Pay) (h : a ∈ p::ps) : cheap costly ts b ⟨a,j::hs⟩=
          decide (moves x k o+due costly (ts.filter fun t => decide (t∉j::hs))≤b) := by
        simp [cheap,remove,hm a h]
      rw [List.filter_map]
      have he := List.filter_congr eq
      simp only [Function.comp_def,he]
      simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,Bool.false_or,decide_eq_true_eq]
      generalize moves x k o+due costly (ts.filter fun t => decide (t∉j::hs))=n
      by_cases h : b<n
      · simp [h,Nat.not_le_of_lt h]
      · simp [h,Nat.le_of_not_lt h]
        rw [List.filter_eq_self.mpr (by simp)]

/-- Authentic tags and the empty-board movement geometry are row-independent. -/
def allowedTags :=
  cache fun x => candidates.filter fun (k,o) => decide (authentic x k o)

def admissible (king x : Sq) :=
  let valid := byKind fun k => decide (¬ Unscreenable k x king)
  (allowedTags.run x).filter fun (k,_) => valid.run k

theorem admissible_eq (r : Raw) (x : Sq) :
    admissible (field r).king x = candidates.filter fun (k,o) => legal r x k o := by
  simp only [admissible,byKind_eq,allowedTags,cache_eq,List.filter_filter]
  apply List.filter_congr
  rintro ⟨k,o⟩ _
  apply Bool.eq_iff_iff.mpr
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq]
  exact and_comm

@[noinline] def shortEntries (r : Raw) (f : Field) (places : List Sq)
    (ts costly : List Request) (w z b : Nat) : List Entry :=
  let d := shortRates r
  let victims := names r
  places.flatMap fun x =>
    let v := byKind (part f ts costly x)
    (admissible f.king x).flatMap fun (k,o) =>
      produce r d victims w z b x v.run k o

theorem shortEntries_eq (r : Raw) (ts costly : List Request) (w z b : Nat) :
    shortEntries r (field r) (squares.filter (space r)) ts costly w z b =
    (entries r ts w z b).filter (cheap costly ts b) := by
  simp only [shortEntries,entries,shortRates_eq,byKind_eq,admissible_eq,List.filter_flatMap]
  apply splice
  intro x _
  apply splice
  rintro ⟨k,o⟩ _
  exact produce_eq _ _ _ _ _ _ _ _ _ _ _

/-! Each request is looked up many times during the recursion. Index by
    request, retaining the input order and multiplicity of each offer. -/
structure Offers where
  members : List Entry
  count : Nat

def offers (es : List Entry) (t : Request) : Offers :=
  let xs := es.filter (serves t)
  ⟨xs,xs.length⟩

def lookup (es : List Entry) (xs : List (Request × Offers)) (t : Request) :=
  match xs.find? (fun x => decide (x.1=t)) with
  | some x => x.2
  | none => offers es t

theorem lookup_eq (es : List Entry) (js : List Request) :
    lookup es (js.map fun t => (t,offers es t))=offers es := by
  funext t
  induction js with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x=t
    · subst x
      simp [lookup]
    · simpa [lookup,h] using ih

def beats (p : Request → Offers) (x y : Request) :=
  if mandatory x ≠ mandatory y then mandatory x
  else decide ((p x).count ≤ (p y).count)

def firstJob (p : Request → Offers) (x : Request) : List Request → Request
  | [] => x
  | y::ys =>
    let z := firstJob p y ys
    if beats p x z then x else z

theorem firstJob_eq (es : List Entry) (x : Request) (xs : List Request) :
    firstJob (offers es) x xs=best es x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [firstJob,best,ih];rfl

def solve (dp : Nat) (p : Request → Offers) (costly : List Request) :
    Nat → List Request → List Pay → Nat → Nat → Nat → Bool → Bool
  | 0,ts,_,w,z,_,opened => okNow dp w z opened && ts.isEmpty
  | fuel+1,ts,used,w,z,b,opened =>
    okNow dp w z opened &&
    match ts with
    | [] => true
    | x::xs =>
      let t := firstJob p x xs
      (p t).members.any fun e =>
        let a := e.pay
        selectable costly ts used w z b opened e &&
          solve dp p costly fuel (remove e ts) (a::used)
            (w-a.cost) (z-cash a) (b-a.moves) (opened || a.opens)

private theorem any_filter {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.filter p).any q=xs.any (fun a => p a && q a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_filter,Bool.and_eq_true_iff,and_assoc]

theorem solve_eq (dp : Nat) (es : List Entry) (costly : List Request)
    (n : Nat) (ts : List Request) (used : List Pay) (w z b : Nat) (opened : Bool) :
    solve dp (offers es) costly n ts used w z b opened =
      go dp es costly n ts used w z b opened := by
  induction n generalizing ts used w z b opened with
  | zero => rfl
  | succ n ih =>
    cases ts with
    | nil => rw [solve,go]
    | cons x xs =>
      simp only [solve,go,firstJob_eq,ih]
      simp only [offers,any_filter,Bool.and_assoc]

@[noinline] def matchAll (dp : Nat) (es : List Entry) (costly js : List Request)
    (w z b : Nat) (index : List (Request × Offers)) :=
  let p := lookup es index
  js.all (fun j => !(p j).members.isEmpty) &&
    solve dp p costly js.length js [] w z b false

theorem matchAll_eq (dp : Nat) (es : List Entry) (costly js : List Request) (w z b : Nat) :
    matchAll dp es costly js w z b (js.map fun t => (t,offers es t)) =
    (js.all (fun j => es.any (serves j)) &&
      go dp es costly js.length js [] w z b false) := by
  simp only [matchAll,lookup_eq,solve_eq]
  congr 1
  congr 1
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [offers,Bool.not_eq_true',List.isEmpty_eq_false_iff,List.any_eq_true]
  constructor
  · intro h
    obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨x,List.mem_filter.mp m⟩
  · rintro ⟨x,m,h⟩
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨m,h⟩)

def sprint (r : Raw) (w z b : Nat) :=
  decide (0<z) &&
  let f := field r
  let js := f.jobs
  let places := squares.filter f.space
  let costly := js.filter (f.priced places)
  let es := shortEntries r f places js costly w z b
  matchAll (drops r) es costly js w z b (js.map fun t => (t,offers es t))

theorem sprint_eq (r : Raw) (w z b : Nat) : sprint r w z b=Scan.test r w z b := by
  rw [←test_eq]
  simp only [sprint,test,jobs_eq,space_eq,priced_eq,shortEntries_eq,matchAll_eq]

#print axioms sprint_eq
end Chess.Post.Match.Scan.Fast
