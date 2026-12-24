import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Constructive.Lists
import Stalemate.Bounds.Ledger.JourneyPawn
import Stalemate.Bounds.Ledger.Delta

/-! Ordered file assignment for pawnset. Its move partition is indexed by
    the sum of minimum charges, which can be smaller than moves actually
    made. The rank bound must therefore use minimum charges throughout. -/
namespace Chess.Ledger
open Kind PawnPath

private theorem sum_perm {xs ys : List Int} (p : List.Perm xs ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp only [List.sum_cons]; arith
  | trans _ _ ih jh => exact ih.trans jh

theorem subset_cost {xs ys : List Sq} {u v : Sq → Int} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) (le : ∀ x ∈ xs, u x ≤ v x) (pos : ∀ x, 0 ≤ v x) :
    (xs.map u).sum ≤ (ys.map v).sum := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    clear nd sub le
    induction ys with
    | nil => exact Int.le_refl _
    | cons a ys ih =>
      have h := pos a
      simp only [List.map_cons,List.sum_cons]; arith
  | cons a xs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    have mem := sub a (by simp)
    letI : BEq Sq := instBEqOfDecidableEq
    have rest : ∀ x ∈ xs, x ∈ ys.erase a := by
      intro x hx
      have diff : x ≠ a := by intro e; subst x; contradiction
      exact (List.finite_mem_erase_of_ne diff).mpr (sub x (by simp [hx]))
    have aux := ih tail rest (fun x hx => le x (by simp [hx]))
    have ha := le a (by simp)
    rw [sum_perm ((List.finite_perm_cons_erase mem).map v)]
    simp only [List.map_cons,List.sum_cons]; exact Int.add_le_add ha aux

variable {b : Board} {l : Labels} {s t : Sq} {k z : Kind} {roof f : Nat}

theorem promotion_unique (good : Valid roof b l) (cap : mass roof .labor b l ≤ 9)
    (hs : s ∈ squares) (ht : t ∈ squares)
    (occ : b s = some (white,k)) (occ' : b t = some (white,z))
    (orig : (l s).origin.2=1) (orig' : (l t).origin.2=1)
    (prom : k≠pawn) (prom' : z≠pawn) : s=t := by
  by_cases ne : s=t
  · exact ne
  let val := fun x => value roof .labor x (b x) (l x)
  have nn (x : Sq) : 0 ≤ val x := by
    unfold val
    cases b x with
    | none => exact Int.le_refl _
    | some u =>
      obtain ⟨c,j⟩ := u
      cases c <;> simp [value]
  have sub : ∀ x ∈ [s,t], x ∈ squares := by simp [hs,ht]
  have lim := subset_cost (u:=val) (by simp [ne]) sub (fun x _ => Int.le_refl _) nn
  have lo := journey_promotion (good.path _ _ occ) orig prom
  have hi := journey_promotion (good.path _ _ occ') orig' prom'
  change ([s,t].map val).sum ≤ mass roof .labor b l at lim
  have nine := Int.le_trans lim cap
  simp [val,value,occ,occ',white] at nine
  arith

namespace FileScan

def slot (b : Board) (l : Labels) (f : Nat) :=
  squares.find? fun x => decide ((l x).origin = (f,1) ∧ (b x).map Prod.fst = some white)

theorem slot_some (e : slot b l f = some s) :
    s ∈ squares ∧ (l s).origin = (f,1) ∧ ∃ k, b s = some (white,k) := by
  unfold slot at e
  have test := List.find?_some e
  obtain ⟨orig,color⟩ := of_decide_eq_true test
  refine ⟨List.mem_of_find?_eq_some e,orig,?_⟩
  cases hx : b s with
  | none => simp [hx] at color
  | some man =>
    obtain ⟨c,k⟩ := man
    simp [hx] at color; exact ⟨k,by rw [color]⟩

theorem slot_complete (good : Valid roof b l) (hs : s ∈ squares)
    (occ : b s = some (white,k)) (orig : (l s).origin=(f,1)) : slot b l f = some s := by
  cases eq : slot b l f with
  | none =>
    have no := List.find?_eq_none.mp eq _ hs
    simp [occ,orig] at no
  | some t =>
    obtain ⟨_,same,_,occ'⟩ := slot_some eq
    rw [good.distinct _ _ _ _ occ' occ (same.trans orig.symm)]

def selected (b : Board) (l : Labels) (fs : List Nat) := fs.filterMap (slot b l)
def files := List.range 8

theorem separate {fs : List Nat} (nd : fs.Nodup) :
    (selected b l fs).Nodup := by
  apply List.pairwise_filterMap.mpr
  apply List.Pairwise.imp _ nd
  intro i j ne x hx y hy eq
  subst y
  have same := (slot_some hx).2.1.symm.trans (slot_some hy).2.1
  exact ne (Prod.mk.inj same).1

def charge (b : Board) (l : Labels) (s : Sq) :=
  if b s = some (white,pawn) then minMoves (l s).origin.1 s.1 s.2 else 5

def drops (b : Board) (l : Labels) (s : Sq) :=
  if b s = some (white,pawn) then minOffers (l s).origin.1 s.1 s.2 else 0

def sumFor (b : Board) (l : Labels) (u : Sq → Nat) (fs : List Nat) :=
  ((selected b l fs).map u).sum

private theorem sum_int (xs : List Sq) (u : Sq → Nat) :
    (((xs.map u).sum : Nat) : Int) = (xs.map (fun x => (u x : Int))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem limits (good : Valid 5 b l) :
    (sumFor b l (charge b l) files : Int) ≤ mass 5 .labor b l ∧
    (sumFor b l (drops b l) files : Int) ≤ mass 5 .arrivals b l := by
  have nd : (selected b l files).Nodup := separate List.finite_nodup_range
  have mem (s : Sq) (h : s ∈ selected b l files) : s ∈ squares := by
    obtain ⟨_,_,e⟩ := List.mem_filterMap.mp h
    exact (slot_some e).1
  have bounds (s : Sq) (h : s ∈ selected b l files) :
      (charge b l s : Int) ≤ value 5 .labor s (b s) (l s) ∧
      (drops b l s : Int) ≤ value 5 .arrivals s (b s) (l s) := by
    obtain ⟨f,_,e⟩ := List.mem_filterMap.mp h
    obtain ⟨_,orig,k,occ⟩ := slot_some e
    have j := good.path _ _ occ
    by_cases isPawn : k=pawn
    · subst k
      have lim := journey_pawn_bounds j (by arith) (by decide)
      simpa [charge,drops,value,occ,white] using lim.2
    · have lim := journey_promotion j (by rw [orig]) isPawn
      simp [charge,drops,value,occ,white,isPawn]
      arith
  unfold sumFor mass
  rw [sum_int,sum_int]
  constructor
  · apply subset_cost nd mem (fun s h => (bounds s h).1)
    intro x
    cases b x with
    | none => exact Int.le_refl _
    | some u => obtain ⟨c,j⟩ := u; cases c <;> simp [value]
  · apply subset_cost nd mem (fun s h => (bounds s h).2)
    intro x
    cases b x with
    | none => exact Int.le_refl _
    | some u => obtain ⟨c,j⟩ := u; cases c <;> simp [value]

theorem sumFor_split (u : Sq → Nat) (xs ys : List Nat) :
    sumFor b l u (xs ++ ys) = sumFor b l u xs + sumFor b l u ys := by
  unfold sumFor selected
  rw [List.filterMap_append,List.map_append]
  generalize List.map u (List.filterMap (slot b l) xs) = ls
  induction ls with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.add_assoc]

def partition (b : Board) (l : Labels) := sumFor b l (charge b l) files

/-- Every prefix reaches a still-affordable call, including the terminal call.
    The weight and drop tests are treated separately. -/
theorem prefix_bound (good : Valid 5 b l) {xs ys : List Nat} (order : files=xs++ys) :
    sumFor b l (charge b l) xs ≤ partition b l ∧
    (sumFor b l (drops b l) xs : Int) ≤ mass 5 .arrivals b l := by
  have h := (limits good).2
  unfold partition
  rw [order,sumFor_split] at h ⊢
  arith

theorem budget_step {xs ys : List Nat} (order : files=xs++f::ys)
    (e : slot b l f = some s) :
    sumFor b l (charge b l) xs + charge b l s ≤ partition b l := by
  unfold partition
  rw [order,sumFor_split]
  have cons : sumFor b l (charge b l) (f::ys) =
      charge b l s + sumFor b l (charge b l) ys := by
    simp [sumFor,selected,e]
  arith

theorem unused {xs ys : List Nat} (order : files=xs++f::ys)
    (e : slot b l f = some s) : s ∉ selected b l xs := by
  intro mem
  have before : f ∈ xs := by
    obtain ⟨i,hi,eq⟩ := List.mem_filterMap.mp mem
    have same := (slot_some eq).2.1.symm.trans (slot_some e).2.1
    exact (Prod.mk.inj same).1 ▸ hi
  have nd' : files.Nodup := List.finite_nodup_range
  rw [order] at nd'
  clear mem order
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨ne,nod⟩ := List.nodup_cons.mp nd'
    rcases List.mem_cons.mp before with rfl|h
    · exact ne (by simp)
    · exact ih h nod

/-- The C++ missing-pawn cutoff is 9, but even before any historical
    material argument the initial scan has just eight files. -/
theorem missing_bound {xs ys : List Nat} (order : files=xs++ys) :
    (xs.filter (fun i => (slot b l i).isNone)).length ≤ 9 := by
  have h := congrArg List.length order
  simp [files] at h
  exact Nat.le_trans (List.length_filter_le _ _) (by arith)

/-- Every surviving ordinary pawn has an actual file in the scan.
    No external list of initial pawn identities is needed. -/
theorem covers_pawns (good : Valid 5 b l) (occ : b s = some (white,pawn)) :
    ∃ f ∈ files, slot b l f = some s := by
  obtain ⟨startFile,home,_,c,trail⟩ :=
    journey_pawn (good.path _ _ occ) (by arith) (by decide)
  have h := invariants trail
  have hs : s ∈ squares := (mem_squares _).mpr ⟨h.1,by arith⟩
  refine ⟨(l s).origin.1,List.mem_range.mpr startFile,slot_complete good hs occ ?_⟩
  exact Prod.ext rfl home

/-- The lower bound on the number of moves, rather than the actual
    number, fits the enumerator's partition and therefore its rank loop. -/
theorem pawn_loop (good : Valid 5 b l) {xs ys : List Nat} (order : files=xs++f::ys)
    (e : slot b l f = some s) (occ : b s = some (white,pawn)) :
    let spent := sumFor b l (charge b l) xs
    let budget := partition b l
    s ∉ selected b l xs ∧ 1 ≤ s.2 ∧
    s.2 ≤ min 6 (if spent ≥ budget then 1 else 2 + budget - spent) ∧
    f - (s.2-1) ≤ s.1 ∧ s.1 ≤ min 7 (f+s.2-1) ∧
    spent + minMoves f s.1 s.2 ≤ budget ∧
    minOffers f s.1 s.2 ≤ (l s).gifts := by
  intro spent budget
  have orig := (slot_some e).2.1
  obtain ⟨_,_,room,c,h⟩ := journey_pawn (good.path _ _ occ) (by arith) (by decide)
  rw [orig] at h
  have inv := invariants h
  obtain ⟨diff,_,offer⟩ := lower_bounds h
  have fit := budget_step order e
  simp only [charge,occ,if_true,orig] at fit
  refine ⟨unused order e,inv.2.1,?_,?_,?_,fit,offer⟩
  · change spent + minMoves f s.1 s.2 ≤ budget at fit
    unfold minMoves at fit
    split at fit <;> split <;> arith
  · change dx f s.1 ≤ s.2-1 at diff
    unfold dx at diff; arith
  · change dx f s.1 ≤ s.2-1 at diff
    unfold dx at diff; arith

/-- In the promotion branch five moves are available, no earlier file
    was promoted, and placement below rank 7 incurs at least one extra. -/
theorem promotion_loop (good : Valid 5 b l) (cap : mass 5 .labor b l ≤ 9)
    {xs ys : List Nat} (order : files=xs++f::ys)
    (e : slot b l f = some s) (occ : b s = some (white,k)) (prom : k≠pawn) :
    sumFor b l (charge b l) xs + 5 ≤ partition b l ∧
    (∀ t ∈ selected b l xs, b t = some (white,pawn)) ∧
    5 + (if s.2 < 7 then 1 else 0) ≤ (l s).paid := by
  obtain ⟨hs,orig,_⟩ := slot_some e
  have o : (l s).origin.2=1 := by rw [orig]
  have fit := budget_step order e
  simp only [charge,occ,Option.some.injEq,Prod.mk.injEq,prom,and_false,if_false] at fit
  refine ⟨fit,?_,journey_promotion (good.path _ _ occ) o prom⟩
  intro t ht
  obtain ⟨i,hi,eq⟩ := List.mem_filterMap.mp ht
  obtain ⟨mem,origin,z,here⟩ := slot_some eq
  by_cases isPawn : z=pawn
  · exact isPawn ▸ here
  · have same := promotion_unique good cap hs mem occ here o (by rw [origin]) prom isPawn
    exact (unused order e (same ▸ ht)).elim

#print axioms promotion_unique
#print axioms limits
#print axioms pawn_loop
#print axioms promotion_loop
end FileScan
end Chess.Ledger
