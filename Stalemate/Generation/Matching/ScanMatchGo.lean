import Stalemate.Generation.Matching.ScanMatchLists
/-! The finite matching recursion. Prioritise mandatory jobs, then
shortest candidate list, then list order. Retaining on a step overflow
can only enlarge the result, so no overflow shortcut is needed here. -/
namespace Chess.Post.Match.Scan
open Ledger Kind Cpp Cpp.Survivor Endpoint Generator.Cpp Reconstruct
open scoped Chess.Generator.Scan.Geo Chess.Generator.Scan
variable {row : Raw} {a : Pay} {t j : Request} {x : Sq} {ts : List Request}
  {w z b W Z B : Nat}

def mandatory : Request → Bool
  | .escape _ => false
  | _ => true

def serves (j : Request) (e : Entry) : Bool := decide (j∈e.hits)

def wins (es : List Entry) (x y : Request) :=
  if mandatory x ≠ mandatory y then mandatory x
  else decide ((es.filter (serves x)).length ≤ (es.filter (serves y)).length)

def best (es : List Entry) (x : Request) : List Request → Request
  | [] => x
  | y::ys =>
    let z := best es y ys
    if wins es x z then x else z

theorem best_mem (es : List Entry) (x : Request) (ts : List Request) :
    best es x ts∈x::ts := by
  induction ts generalizing x with
  | nil => exact List.mem_cons_self
  | cons y ys ih =>
    rw [best]
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih y)

def okNow (dp w z : Nat) (opened : Bool) :=
  decide ((opened=false → 0<z) ∧ dp≤z+w)

def go (dp : Nat) (es : List Entry) (costly : List Request) :
    Nat → List Request → List Pay → Nat → Nat → Nat → Bool → Bool
  | 0,ts,_,w,z,_,opened => okNow dp w z opened && ts.isEmpty
  | fuel+1,ts,used,w,z,b,opened =>
    okNow dp w z opened &&
    match ts with
    | [] => true
    | x::xs =>
      let t := best es x xs
      es.any fun e =>
        let a := e.pay
        serves t e && selectable costly ts used w z b opened e &&
          go dp es costly fuel (remove e ts) (a::used)
            (w-a.cost) (z-cash a) (b-a.moves) (opened || a.opens)

def drops (row : Raw) := (getF row 20).toNat

theorem shorter {e : Entry} (mem : t∈ts) (yes : t∈e.hits) :
    (remove e ts).length < ts.length := by
  unfold remove
  induction ts with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.filter_cons,List.length_cons]
    split
    · next stay =>
      have ne : t≠y := by
        intro eq; subst y; simp [yes] at stay
      exact Nat.succ_lt_succ (ih ((List.mem_cons.mp mem).resolve_left ne))
    · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem go_ok {fuel steps : Nat} {used : List Pay} {opened : Bool}
    (accept : Go (restricted row) W Z B steps ts used w z b opened)
    (sub : ts ⊆ tasks row) (lim : ts.length≤fuel) :
    go (drops row) (choices row W Z B) (marked row) fuel ts used w z b opened=true := by
  induction fuel generalizing steps ts used w z b opened with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero lim)
    subst ts
    cases steps <;> rw [Go] at accept <;>
      exact (Bool.and_eq_true ..).mpr ⟨decide_eq_true (And.intro accept.1 accept.2.1),rfl⟩
  | succ fuel ih =>
    cases steps with
    | zero =>
      rw [Go] at accept
      rw [go.eq_def,accept.2.2]
      exact (Bool.and_eq_true ..).mpr ⟨decide_eq_true (And.intro accept.1 accept.2.1),rfl⟩
    | succ steps =>
      rw [Go] at accept
      rw [go.eq_def]
      refine (Bool.and_eq_true ..).mpr ⟨decide_eq_true (And.intro accept.1 accept.2.1),?_⟩
      cases ts with
      | nil => rfl
      | cons x xs =>
        have choose := best_mem (choices row W Z B) x xs
        obtain ⟨a,listed,old,moves,price,cost,quiet,rest⟩ := accept.2.2 _ choose
        obtain ⟨entryOn,hit⟩ := listed_entry (sub choose) listed
        have shrinks := shorter choose hit
        rw [remove_eq a sub] at shrinks
        have more : (restricted row).next a (x::xs) ⊆ tasks row :=
          fun _ m => sub (List.mem_filter.mp m).1
        refine List.any_eq_true.mpr ⟨entry row a,entryOn,(Bool.and_eq_true ..).mpr
          ⟨(Bool.and_eq_true ..).mpr ⟨decide_eq_true hit,can_select sub old moves price cost quiet⟩,?_⟩⟩
        dsimp only
        rw [remove_eq a sub,cash_eq]
        exact ih rest more (by omega)

def test (row : Raw) (w z b : Nat) : Bool :=
  decide (0<z) &&
  let js := tasks row
  let es := choices row w z b
  js.all (fun j => es.any (serves j)) &&
    go (drops row) es (marked row) js.length js [] w z b false

theorem passes (s : success (restricted row) w z b) :
    test row w z b=true := by
  obtain ⟨positive,lists,steps,tree⟩ := s
  rw [←tasks_eq] at lists tree
  refine (Bool.and_eq_true ..).mpr ⟨decide_eq_true positive,(Bool.and_eq_true ..).mpr
    ⟨List.all_eq_true.mpr ?_,go_ok tree (List.Subset.refl _) (Nat.le_refl _)⟩⟩
  intro j mem
  obtain ⟨_,listed⟩ := lists _ mem
  obtain ⟨here,hit⟩ := listed_entry mem listed
  exact List.any_eq_true.mpr ⟨_,here,decide_eq_true hit⟩

#print axioms passes
end Chess.Post.Match.Scan

