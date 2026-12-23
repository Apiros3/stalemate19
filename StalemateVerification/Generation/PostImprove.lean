import PostRates

/-! Logical interpretation of the intersection test in Path::get.
    The i-th mask contains exactly the first arrivals which save more than
    i on this endpoint. Each query needs at most the nine entries in C++. -/
namespace Chess.Post.Tables
open Ledger Kind Cpp
variable {d n i : Nat} {f : Sq → Nat} {xs : List Sq}
    {h o s : Sq} {k : Kind} {δ : Sq → Nat} {strong : Bool}

def improve (f : Sq → Nat) (d i : Nat) (h : Sq) := decide (f h + i < d)

def get (f : Sq → Nat) (d : Nat) (xs : List Sq) : Nat → Nat → Nat
  | 0,i => d-i
  | n+1,i => if xs.any (improve f d i) then get f d xs n (i+1) else d-i

theorem any_improve (ix : i≤d) :
    xs.any (improve f d i)=true ↔ cheapest f d xs+i<d := by
  obtain ⟨_,below⟩ := cheapest_bound f d xs
  constructor
  · intro yes
    obtain ⟨h,mem,cheap⟩ := List.any_eq_true.mp yes
    have lim := below h mem
    have better : f h+i<d := of_decide_eq_true cheap
    omega
  · intro strict
    apply Classical.byContradiction
    intro no
    have floor : d-i ≤ cheapest f d xs := by
      apply bound_cheapest (by omega)
      intro h hh
      by_cases less : f h+i<d
      · exact (no (List.any_eq_true.mpr ⟨h,hh,decide_eq_true less⟩)).elim
      omega
    omega

theorem get_result (enough : d ≤ cheapest f d xs+i+n)
    (prefixOK : cheapest f d xs + i ≤ d) :
    get f d xs n i = cheapest f d xs := by
  induction n generalizing i with
  | zero => rw [get]; omega
  | succ n ih =>
    rw [get]
    split
    · next hit =>
      have saved := (any_improve (by omega : i≤d)).mp hit
      exact ih (by omega) (by omega)
    · next no =>
      have l := mt (any_improve (xs:=xs) (f:=f) (by omega : i≤d)).mpr no
      omega

theorem get_nine (fits : d ≤ cheapest f d xs + 8) :
    get f d xs 9 0 = cheapest f d xs ∧ xs.any (improve f d 8)=false := by
  have low := (cheapest_bound f d xs).1
  refine ⟨get_result (by omega) (by omega),?_⟩
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨h,mem,hit⟩ := List.any_eq_true.mp yes
  have better : f h+8<d := of_decide_eq_true hit
  have := (cheapest_bound f d xs).2 h mem
  omega

set_option maxRecDepth 16384
set_option maxHeartbeats 25000000

def rangeOK (x : Nat) (s : Sq) :=
  let k := baseKind x
  let d := ride k (x,0) s
  decide (d≤4 ∨ (k=knight ∧ d≤5) ∨ (k=king ∧ d≤7) ∨ d=99)

theorem rangeChecked : (files.all fun x => squares.all (rangeOK x))=true := by decide +kernel

def homeOK (x : Nat) (h : Sq) :=
  let k := baseKind x
  let d := ride k (x,0) h
  decide ((k=knight → 2≤d) ∧ (k=king → 6≤d))

theorem homeChecked : (files.all fun x => origins.all (homeOK x))=true := by decide +kernel

theorem valid_officer (on : s∈squares) (file : o.1<8) (row : o.2=0) (z : k=baseKind o.1)
    (maximal : direct strong k o s≤18) (h : Sq) (hh : h∈landings δ) :
    direct strong k o s ≤ visit strong δ k o h s + 8 := by
  obtain ⟨x,y⟩ := o
  change y=0 at row; subst y
  change k=baseKind x at z; subst k
  have bits : x∈files := List.mem_range.mpr file
  have a := List.all_eq_true.mp (List.all_eq_true.mp rangeChecked _ bits) _ on
  have b := List.all_eq_true.mp (List.all_eq_true.mp homeChecked _ bits) _ (spot hh).1
  simp only [rangeOK,homeOK,decide_eq_true_eq] at a b
  have bound : ride (baseKind x) (x,0) s≤4 ∨
      (ride (baseKind x) (x,0) s≤5 ∧ 2≤ride (baseKind x) (x,0) h) ∨
      (ride (baseKind x) (x,0) s≤7 ∧ 6≤ride (baseKind x) (x,0) h) ∨
      ride (baseKind x) (x,0) s=99 := by
    rcases a with low|⟨kn,c⟩|⟨ki,c⟩|impossible
    · exact .inl low
    · exact .inr (.inl ⟨c,b.1 kn⟩)
    · exact .inr (.inr (.inl ⟨c,b.2 ki⟩))
    · exact .inr (.inr (.inr impossible))
  cases strong <;> simp [direct,fee,visit] at maximal ⊢ <;> omega

theorem officer_get (on : s∈squares) (file : o.1<8) (row : o.2=0) (z : k=baseKind o.1)
    (maximal : direct strong k o s≤18) :
    get (fun h => visit strong δ k o h s) (direct strong k o s) (landings δ) 9 0 =
      value strong δ k o s := by
  apply (get_nine _).1
  exact bound_shift (by omega) (valid_officer on file row z maximal)

#print axioms officer_get
end Chess.Post.Tables
