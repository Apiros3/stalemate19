import Stalemate.Generation.Matching.ScanMatchOffers
/-! Precompute the hit list of each payment and the mandatory
priced requests once, before the recursive matching traversal. -/
namespace Chess.Post.Match.Scan
open Ledger Kind Cpp Cpp.Survivor Endpoint Generator.Cpp Reconstruct
open scoped Chess.Generator.Scan.Geo Chess.Generator.Scan
variable {row : Raw} {a : Pay} {t j : Request} {x : Sq} {ts : List Request}
  {w z b W Z B : Nat}

structure Entry where
  pay : Pay
  hits : List Request

def entry (r : Raw) (a : Pay) : Entry :=
  ⟨a,(tasks r).filter (hit r a)⟩

def marked (r : Raw) := (tasks r).filter (priced r)

def remove (e : Entry) (ts : List Request) :=
  ts.filter fun t => decide (t∉e.hits)

def due (costly ts : List Request) :=
  (ts.filter fun t => decide (t∈costly)).length

theorem hits_iff (mem : t∈tasks row) :
    t∈(entry row a).hits ↔ (restricted row).hit a t := by
  simp [entry,hit_iff,mem]

theorem remove_eq (a : Pay) (sub : ts ⊆ tasks row) :
    remove (entry row a) ts=(restricted row).next a ts := by
  rw [←remaining_eq]
  unfold remove remaining
  apply List.filter_congr
  intro t mt
  simp only [entry,List.mem_filter,sub mt,true_and]
  cases hit row a t <;> decide

theorem due_eq (sub : ts ⊆ tasks row) :
    due (marked row) ts=(restricted row).count ts := by
  rw [←count_eq]
  unfold due count
  congr 1
  apply List.filter_congr
  intro t mt
  simp only [marked,List.mem_filter,sub mt,true_and]
  cases priced row t <;> decide

def small (w z b : Nat) (a : Pay) :=
  decide (a.moves ≤ b ∧ a.cost ≤ w ∧ (a.quiet → 1<z ∨ a.opens=true))

def cheap (costly ts : List Request) (b : Nat) (e : Entry) :=
  decide (e.pay.moves + due costly (remove e ts) ≤ b ∧ e.hits≠[])

def choices (row : Raw) (w z b : Nat) :=
  let ts := tasks row
  let costly := marked row
  (((pool row).filter (small w z b)).map (entry row)).filter (cheap costly ts b)

theorem listed_entry (mem : t∈tasks row) (v : listed (restricted row) W Z B a t) :
    entry row a ∈ choices row W Z B ∧ t∈(entry row a).hits := by
  obtain ⟨legal,hits,moves,extra,quiet,cost⟩ := v
  have hitOK := (hits_iff mem).mpr hits
  refine ⟨List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a,List.mem_filter.mpr
      ⟨pool_mem legal,decide_eq_true (And.intro moves ⟨cost,quiet⟩)⟩,rfl⟩,?_⟩,hitOK⟩
  have sub : remove (entry row a) (tasks row) ⊆ tasks row :=
    fun _ h => (List.mem_filter.mp h).1
  simp only [cheap,decide_eq_true_eq]
  rw [due_eq sub,remove_eq a (List.Subset.refl _),tasks_eq]
  exact ⟨extra,List.ne_nil_of_mem hitOK⟩

def apart (a b : Pay) := decide (a.who≠b.who ∧ a.x≠b.x ∧
    (a.victim=none ∨ a.victim≠b.victim))

theorem apart_of_separate {x : Pay} (v : a.separate x) : apart a x=true := by
  apply decide_eq_true
  refine ⟨v.1,v.2.1,?_⟩
  cases h : a.victim with
  | none => exact .inl rfl
  | some i => exact .inr (Ne.symm (v.2.2 i h))

def cash (a : Pay) : Nat := if a.quiet then 1 else 0

theorem cash_eq (a : Pay) : cash a=a.quietCost := by
  unfold cash Pay.quietCost
  congr 1

def selectable (costly ts : List Request) (used : List Pay)
    (w z b : Nat) (opened : Bool) (e : Entry) : Bool :=
  let a := e.pay
  decide (a.moves≤b ∧ a.cost≤w ∧
      (a.quiet → 0<z ∧ (1<z ∨ opened=true ∨ a.opens=true))) &&
    used.all (apart a) && decide (due costly (remove e ts)≤b-a.moves)

theorem can_select {used : List Pay} {opened : Bool} (sub : ts ⊆ tasks row)
    (old : ∀ x∈used, a.separate x) (moves : a.moves≤b)
    (price : (restricted row).count ((restricted row).next a ts)≤b-a.moves)
    (cost : a.cost≤w) (quiet : a.quiet → 0<z ∧ (1<z ∨ opened=true ∨ a.opens=true)) :
    selectable (marked row) ts used w z b opened (entry row a)=true := by
  have rem : remove (entry row a) ts ⊆ tasks row :=
    fun _ h => sub (List.mem_filter.mp h).1
  simp only [selectable,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  rw [due_eq rem,
    remove_eq a sub]
  exact ⟨⟨⟨moves,cost,quiet⟩,fun x hx => apart_of_separate (old x hx)⟩,price⟩

#print axioms listed_entry
#print axioms can_select
end Chess.Post.Match.Scan

