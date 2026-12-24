import Stalemate.Generation.Filters.FilterPeople

/-! Common choice semantics for mob/strong.h, mob/light.h and mob/capture.h.
    A group's prices are recorded net of its prepaid compulsory square.
    The two opening bits are reusable flags, not exclusive identities. -/
namespace Chess.Post
open Kind Ledger Endpoint Generator.Cpp Generator.Cpp.Cover
noncomputable section

structure Metric where
  cost : Sq → Kind → Tag → Nat
  claim : Int
  opening : Nat
  promo : Nat
  low : Sq → Nat
  half : Bool

def Metric.grade (f : Metric) (a : Sq) (z : Kind) (who : Tag) : Nat :=
  if who=none then f.opening else
  let c := f.cost a z who
  if 0<c ∧ (z=knight ∨ z=pawn) then
    if f.half ∧ c=1 then 1 else f.opening
  else 0

def Metric.advance (f : Metric) (i : Input) (a : Sq) : Int :=
  if i.caps a ∧ a.2<6 then f.claim else 0

def Metric.net (f : Metric) (i : Input) (a : Sq) (z : Kind) (who : Tag) :=
  (f.cost a z who:Int) - f.advance i a

structure Flags where
  men : Tag → Prop
  level : Nat → Prop

def Flags.initial (prepaid : Bool) (opening : Nat) : Flags :=
  ⟨fun _ => False,fun n => prepaid=true ∧ opening=n⟩

def Flags.plus (x y : Flags) : Flags :=
  ⟨fun m => x.men m ∨ y.men m,fun n => x.level n ∨ y.level n⟩

def Flags.fresh (x y : Flags) := ∀ m, x.men m → ¬ y.men m

def Flags.ask (x : Flags) (opening : Nat) (b : Int) :=
  0≤b ∧ ∀ k : Nat, (∀ n, x.level n → n≤k) → (opening:Int) - k ≤ b

theorem Flags.swap (u v w : Flags) : (u.plus v).plus w=(u.plus w).plus v := by
  unfold plus; congr 1 <;> funext m <;> exact propext (by
    simp only; constructor
    · rintro ((h|h)|h)
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)
    · rintro ((h|h)|h)
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h))

structure Bid where
  flags : Flags
  hits : Mask
  fee : Int
  hitsDec : DecidablePred hits

attribute [instance] Bid.hitsDec

def Metric.emit (f : Metric) (i : Input) (p : Mask) [DecidablePred p]
    (z : Sq → Kind) (tag : Sq → Tag) (bound : ∀ a, p a → a ∈ squares) : Bid :=
  ⟨⟨fun m => ∃ a, p a ∧ tag a=m,
    fun n => ∃ a, p a ∧ f.grade a (z a) (tag a)=n⟩,
   attacksBy i p z,
   (sumAt p fun a => f.net i a (z a) (tag a)),
   decAttacksBy i p z bound⟩

def truthful (f : Metric) (i : Input) (p : Mask) (z : Sq → Kind) (tag : Sq → Tag) :=
  (∀ a, p a → a ∈ squares ∧ authentic a (z a) (tag a) ∧
    ¬Unscreenable (z a) a i.king ∧
    (tag a=none → f.promo ≤ f.cost a (z a) (tag a))) ∧
  (∀ a b, p a → p b → tag a=tag b → a=b)

/-- A pin can use one man on the common square or a pair with distinct
    identities. `Job.legal` takes the union with the shared blocker. -/
def raw (f : Metric) (i : Input) (j : Job) (x : Bid) :=
  ∃ p, ∃ d : DecidablePred p, ∃ z tag, ∃ bound : ∀ a, p a → a ∈ squares,
    j.legal i z p ∧ truthful f i p z tag ∧ x=@Metric.emit f i p d z tag bound

def extra (f : Metric) (i : Input) (x : Bid) :=
  ∃ a z tag, ∃ on : a ∈ squares, i.free a ∧ truthful f i (fun t => t=a) z tag ∧
    f.low a ≤ f.cost a (z a) (tag a) ∧ x=f.emit i (fun t => t=a) z tag (by
      intro t eq; subst t; exact on)

def Better (x y : Bid) :=
  x.flags=y.flags ∧ x.fee ≤ y.fee ∧ ∀ t, y.hits t → x.hits t

theorem Better.refl (x : Bid) : Better x x := ⟨rfl,Int.le_refl _,fun _ h => h⟩
theorem Better.trans {x y z : Bid} (h : Better x y) (g : Better y z) : Better x z :=
  ⟨h.1.trans g.1,Int.le_trans h.2.1 g.2.1,fun t m => h.2.2 _ (g.2.2 t m)⟩

section
-- Abstract bids carry arbitrary predicate flags. The optional list reduction
-- takes its comparison explicitly. Route.compiled needs only Prepared.
variable [DecidableRel Better]

/-- Group::merge preserves identities and opening bits when deleting a bid. -/
def merge (x : Bid) : List Bid → List Bid
  | [] => [x]
  | y::ys =>
    if Better y x then y::ys
    else if Better x y then merge x ys
    else y::merge x ys

def reduce : List Bid → List Bid
  | [] => []
  | x::xs => merge x (reduce xs)

theorem mergeBetter (x : Bid) {op : Bid} {xs : List Bid} (mem : op ∈ x::xs) :
    ∃ a ∈ merge x xs, Better a op := by
  induction xs generalizing op with
  | nil =>
    rw [List.mem_singleton.mp mem]
    exact ⟨x,List.mem_cons_self,.refl _⟩
  | cons y ys ih =>
    rw [merge]
    split
    · next d =>
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨_,List.mem_cons_self,d⟩
      · exact ⟨_,m,.refl _⟩
    split
    · next d =>
      rcases List.mem_cons.mp mem with a|tail
      · exact ih (by simp [a])
      rcases List.mem_cons.mp tail with e|inTail
      · obtain ⟨z,hz,dom⟩ := ih (op:=x) List.mem_cons_self
        subst op; exact ⟨z,hz,dom.trans d⟩
      · exact ih (List.mem_cons_of_mem _ inTail)
    · rcases List.mem_cons.mp mem with rfl|tail
      · obtain ⟨z,hz,dom⟩ := ih (op:=op) List.mem_cons_self
        exact ⟨_,List.mem_cons_of_mem _ hz,dom⟩
      rcases List.mem_cons.mp tail with rfl|more
      · exact ⟨_,List.mem_cons_self,.refl _⟩
      obtain ⟨z,hz,dom⟩ := ih (List.mem_cons_of_mem _ more)
      exact ⟨_,List.mem_cons_of_mem _ hz,dom⟩

theorem reduceBetter {op : Bid} {xs : List Bid} (mem : op ∈ xs) :
    ∃ a ∈ reduce xs, Better a op := by
  induction xs generalizing op with
  | nil => contradiction
  | cons x xs ih =>
    rw [reduce]
    rcases List.mem_cons.mp mem with rfl|m
    · exact mergeBetter _ List.mem_cons_self
    obtain ⟨y,hy,dom⟩ := ih m
    obtain ⟨z,hz,dominates⟩ := mergeBetter x (List.mem_cons_of_mem _ hy)
    exact ⟨z,hz,dominates.trans dom⟩

end

structure Rack where
  bids : Bid → Prop
  floor : Int

def before (f : Metric) (i : Input) (j : Job) : Rack := ⟨raw f i j,0⟩

/-- The mandatory scan may replace an admissible bid by a cheaper
    one with identical flags and a larger attack mask. -/
structure Prepared (f : Metric) (i : Input) (j : Job) (b : Int) (g : Rack) : Prop where
  keep : ∀ x, raw f i j x → x.fee ≤ b → ∃ y, g.bids y ∧ Better y x
  min : ∀ x, g.bids x → g.floor ≤ x.fee

theorem reduced [DecidableRel Better] {f : Metric} {i : Input} {j : Job} {b low : Int} {xs : List Bid}
    (all : ∀ x, raw f i j x → x.fee ≤ b → x ∈ xs)
    (bound : ∀ x ∈ reduce xs, low ≤ x.fee) :
    Prepared f i j b ⟨fun x => x ∈ reduce xs,low⟩ :=
  ⟨fun x h cap => reduceBetter (all x h cap),bound⟩

/-- Optional men are enumerated lazily, bounded by maxExtra. -/
inductive Finish (f : Metric) (i : Input) (cap : Int) : Mask → Flags → Int → Prop where
  | done {m : Mask} {u : Flags} {b : Int} (empty : ∀ t, ¬m t)
      (opening : u.ask f.opening b) : Finish f i cap m u b
  | next {m : Mask} {u : Flags} {b : Int} {t : Sq} {x : Bid}
      (pick : ∃ d : DecidablePred m, @firstBit m d = some t) (live : m t)
      (offered : extra f i x) (visible : x.fee ≤ cap)
      (hit : x.hits t) (ok : u.fresh x.flags)
      (nonneg : 0 ≤ x.fee) (cheap : x.fee ≤ b)
      (tail : Finish f i cap (removes m x.hits) (u.plus x.flags) (b-x.fee)) :
      Finish f i cap m u b

inductive Select (f : Metric) (i : Input) (cap : Int) : List Rack → Mask → Flags → Int → Prop where
  | finish {m : Mask} {u : Flags} {b : Int} (tail : Finish f i cap m u b) :
      Select f i cap [] m u b
  | step {gs : List Rack} {g : Rack} {m : Mask} {u : Flags} {b : Int} {x : Bid}
      (offered : g.bids x) (ok : u.fresh x.flags)
      (nonneg : g.floor ≤ x.fee) (cheap : x.fee ≤ b+g.floor)
      (tail : Select f i cap gs (removes m x.hits) (u.plus x.flags) (b+g.floor-x.fee)) :
      Select f i cap (g::gs) m u b

#print axioms reduced
end
end Chess.Post
