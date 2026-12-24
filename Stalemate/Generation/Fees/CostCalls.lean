import Stalemate.Generation.Fees.CostPrice
/-! Tabulate the finite origin choices and cost increments in scanCalls,
    and filter the affordable king squares before testing pawn occupancy.
    Unknown origins and larger budgets fall back to the original formulas. -/
namespace Chess.Generator.Scan.Rapid
open Chess.Cpp Chess.Ledger Chess.Kind Chess.Generator.Cpp
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

structure Edge where
  code : Int
  dest : Sq
  left : Nat
  promotion : Bool
  miss : Nat
  d : Int
  e : Int
  saved : Nat

private def makeEdge (supp : Bool) (a : Sq) (rem : Nat) (prom : Bool) (c : Int) : Edge :=
  let d := (Pawnset.splits supp a c).1
  ⟨c,Keys.dest c,rem-Pawnset.pcost a c,prom || decide (c = -2),Pawnset.lost c,d,
    cachedPrice supp a c - d,cachedPrice false a c⟩

private def edges (supp : Bool) (a : Sq) (rem : Nat) (prom : Bool) :=
  ((Pawnset.choices a rem prom).filter fun c => decide (Pawnset.pcost a c ≤ rem)).map
    (makeEdge supp a rem prom)

private def Edge.next (e : Edge) (s : Pawnset.State) : Pawnset.State :=
  ⟨e.left,if 0≤e.code then e.dest::s.used else s.used,e.promotion,s.miss+e.miss,
    s.d+e.d,s.e+e.e,s.saved+e.saved⟩

private theorem next_eq (supp : Bool) (s : Pawnset.State) (a : Sq) (c : Int) :
    (makeEdge supp a s.rem s.prom c).next s=s.next supp a c := by
  simp only [makeEdge,Edge.next,Pawnset.splits,cachedPrice_eq,Pawnset.State.next,put]

private def tab10 {α : Type} (f : Nat → α) :=
  ((List.range 10).map f).toArray
private def byBudget {α : Type} (f : Nat → α) (a : Array α) (n : Nat) :=
  match a[n]? with
  | some data => data
  | none => f n

private theorem byBudget_eq {α : Type} (f : Nat → α) (n : Nat) :
    byBudget f (tab10 f) n=f n := by
  by_cases h : n<10
  · simp [byBudget,tab10,List.getElem?_range h]
  · simp [byBudget,tab10,List.getElem?_eq_none (show (List.range 10).length ≤ n by simp;omega)]

private def book (supp prom : Bool) :=
  ((List.range 8).map fun i => tab10 fun rem => edges supp (i,1) rem prom).toArray

private def books : Bool → Bool → Array (Array (List Edge))
  | false,false => book false false
  | false,true => book false true
  | true,false => book true false
  | true,true => book true true

@[noinline] private def lookup (supp : Bool) (a : Sq) (rem : Nat) (prom : Bool) :=
  if a.2=1 then
    match (books supp prom)[a.1]? with
    | some data => byBudget (fun n => edges supp a n prom) data rem
    | none => edges supp a rem prom
  else edges supp a rem prom

private theorem lookup_eq (supp : Bool) (a : Sq) (rem : Nat) (prom : Bool) :
    lookup supp a rem prom=edges supp a rem prom := by
  have key : books supp prom = book supp prom := by cases supp <;> cases prom <;> rfl
  obtain ⟨i,r⟩ := a
  by_cases rank : r=1
  · subst r
    by_cases h : i<8
    · simp [lookup,key,book,List.getElem?_range h,byBudget_eq]
    · simp [lookup,key,book,List.getElem?_eq_none (show (List.range 8).length ≤ i by simp;omega)]
  · simp [lookup,rank]

def calls (supp : Bool) : List Sq → Pawnset.State → (List Int → Bool) → Bool
  | [], s, k =>
    if s.rem=0 ∧ s.miss≤9 ∧ s.d+s.e≤9 ∧ (supp=true → ↑s.saved≠s.d+s.e)
      then k [] else true
  | a::ids, s, k =>
    if s.miss≤9 ∧ s.d+s.e≤9 then
      (lookup supp a s.rem s.prom).all fun e =>
        if 0≤e.code → e.dest ∉ s.used then
          calls supp ids (e.next s) (fun tail => k (e.code::tail))
        else true
    else true

theorem calls_eq (supp : Bool) (ids : List Sq) (s : Pawnset.State) (k : List Int → Bool) :
    calls supp ids s k=scanCalls supp ids s k := by
  induction ids generalizing s k with
  | nil => rfl
  | cons a ids ih =>
    rw [calls,scanCalls]
    split
    · simp only [lookup_eq,edges,List.all_map,Function.comp_def,ih,next_eq]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true,List.mem_filter,decide_eq_true_eq]
      have eq (c : Int) :
          (makeEdge supp a s.rem s.prom c).code=c ∧
          (makeEdge supp a s.rem s.prom c).dest=Keys.dest c := ⟨rfl,rfl⟩
      simp only [fun c => (eq c).1,fun c => (eq c).2]
      apply forall_congr'
      intro c
      by_cases h : Pawnset.pcost a c ≤ s.rem <;> simp [h]
    · rfl

private def affordable (cs : Option Bool) (d : Nat) :=
  squares.filter fun k => decide (d+trip officerDistance cs k (4,0) king≤9)

private def kingTable : Option Bool → Array (List Sq)
  | none => tab10 (affordable none)
  | some true => tab10 (affordable (some true))
  | some false => tab10 (affordable (some false))

@[noinline] def kingSquares (d : Nat) (slots : List Int) (cs : Option Bool) : List Sq :=
  let used := Pawnset.taken slots
  (byBudget (affordable cs) (kingTable cs) d).filter fun k => decide (k∉used)

theorem kingSquares_eq (d : Nat) (slots : List Int) (cs : Option Bool) :
    kingSquares d slots cs =
      squares.filter fun k => decide
        (k∉Pawnset.taken slots ∧ d+trip officerDistance cs k (4,0) king≤9) := by
  have key : kingTable cs=tab10 (affordable cs) := by rcases cs with _|(_|_) <;> rfl
  simp only [kingSquares,key,byBudget_eq,affordable,List.filter_filter]
  apply List.filter_congr
  intro k _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]

#print axioms calls_eq
#print axioms kingSquares_eq
end Chess.Generator.Scan.Rapid
