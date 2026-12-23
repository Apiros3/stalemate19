import ReserveGeo
/-! Sparse predecessor lists and the reverse survivor scan. -/
namespace Chess.Cpp.Victim.Exec.Fast.Peel
open Ledger Deaths Survivor Kind
attribute [local irreducible] levels
variable {q : Pos} {d : Deaths.Table} {r : Residual} {a s t : Sq} {z : Kind}
  {l : Labels}

def live (r : Residual) (q : Pos) (s : Sq) : Option Kind :=
  if inside s && r.keep s then
    (q.board s).bind fun p => if p.1 then some p.2 else none
  else none

theorem live_iff : live r q s=some z ↔ Held r q s z := by
  cases h : q.board s with
  | none => simp [live,h,Held]
  | some p =>
    rcases p with ⟨_|_,k⟩ <;>
      simp [live,h,Held,inside,mem_squares,white,and_assoc]

theorem vacant : (live r q s).isNone=true ↔ NoMan r q s := by
  unfold NoMan
  simp only [←live_iff]
  cases live r q s <;> simp

theorem present : (live r q s).isSome=true ↔ ∃ z, Held r q s z := by
  simp only [←live_iff]
  cases live r q s <;> simp

def markLive (d : Deaths.Table) (extra : Sq → Bool) (q : Pos) (l : Labels)
    (r : Residual) : Labels := fun s =>
  let a := (l s).origin
  let k := refCost d.mode a
  if (live r q s).isSome then
    { l s with paid := if refSquare d.mode a≠s ∨ lane d.mode a=true ∨ extra a=true
       then max (k+1) (l s).paid else min k (l s).paid }
  else l s

theorem markLive_eq (d : Deaths.Table) (extra : Sq → Bool) (q : Pos) (l : Labels)
    (r : Residual) : markLive d extra q l r = label d extra q l r := by
  rw [label_eq]
  funext s
  simp only [markLive,Survivor.mark,Moving]
  split
  · next h => rw [if_pos (present.mp h)]
              by_cases f : refSquare d.mode (l s).origin ≠ s ∨ lane d.mode (l s).origin = true ∨ extra (l s).origin = true <;> simp [f]
  · next h => rw [if_neg (mt present.mpr h)]

local instance (k : Kind) (s t : Sq) : Decidable (OfficerStep k s t) :=
  by unfold OfficerStep; infer_instance
local instance (k : Kind) (s t : Sq) : Decidable (CanTravel k s t) :=
  by unfold CanTravel; infer_instance

def arcs (z : Kind) (t : Sq) :=
  squares.filter fun s => decide (CanTravel z s t)

def bank : Kind → Box (List Sq)
  | pawn => cache (arcs pawn)
  | knight => cache (arcs knight)
  | king => cache (arcs king)
  | rook => cache (arcs rook)
  | queen => cache (arcs queen)
  | bishop => cache (arcs bishop)

theorem bank_eq (z : Kind) : (bank z).run=arcs z := by cases z <;> exact cache_eq _

def route (s t : Sq) := squares.filter (between s t)
def routes := cache fun s => cache (route s)

def clearWay (r : Residual) (q : Pos) (s t : Sq) :=
  (live r q s).isNone && ((routes.run s).run t).all fun u => (live r q u).isNone

theorem clearWay_iff : clearWay r q s t=true ↔
    NoMan r q s ∧ ∀ u∈squares, between s t u=true → NoMan r q u := by
  simp only [clearWay,routes,cache_eq,route,List.all_eq_true,List.mem_filter,
    Bool.and_eq_true,vacant,and_imp]

def predecessor (d : Deaths.Table) (r : Residual) (q : Pos) (a : Sq) (z : Kind) (t : Sq) :=
  let budget := r.allowance a
  if budget = 1 then
    let src := refSquare d.mode a
    inside src && clearWay r q src t
  else
    (bank z).run t |>.any fun s =>
      decide (d.reach a s ≤ min 9 (budget-1)) && clearWay r q s t

theorem pred_iff : predecessor d r q a z t=true ↔ Predecessor d r q a z t := by
  by_cases one : r.allowance a=1
  · simp only [predecessor,Predecessor,one,if_true,Bool.and_eq_true,inside,clearWay_iff,
      decide_eq_true_eq,mem_squares]
    constructor
    · exact fun h => ⟨_,h.1,h.2.1,h.2.2,rfl⟩
    · rintro ⟨_,hs,n,w,rfl⟩; exact ⟨hs,n,w⟩
  · simp only [predecessor,Predecessor,if_neg one,Bool.and_eq_true,bank_eq,
      List.any_eq_true,arcs,List.mem_filter,decide_eq_true_eq,clearWay_iff]
    exact ⟨fun ⟨s,⟨on,travel⟩,limit,n,w⟩ => ⟨s,on,n,w,travel,limit⟩,
      fun ⟨s,on,n,w,travel,limit⟩ => ⟨s,⟨on,travel⟩,limit,n,w⟩⟩

def removable (d : Deaths.Table) (q : Pos) (l : Labels) (r : Residual) (s : Sq) :=
  (live r q s).any fun z =>
    decide (refCost d.mode (l s).origin < (l s).paid) && predecessor d r q (l s).origin z s

theorem removable_iff : removable d q l r s=true ↔ CanRemove d q l r s := by
  simp only [removable,CanRemove,Active,←live_iff]
  cases live r q s <;> simp [pred_iff]

def scanList (d : Deaths.Table) (q : Pos) (l : Labels) : List Sq → Residual → Residual
  | [],w => w
  | s::xs,w =>
    if removable d q l w s then scanList d q l xs (removeAt w s) else scanList d q l xs w

theorem scanList_eq (xs : List Sq) : scanList d q l xs r=pass d q l xs r := by
  induction xs generalizing r with
  | nil => rfl
  | cons s xs ih =>
    simp only [scanList,pass,ih]
    split
    · next h => rw [if_pos (removable_iff.mp h)]
    · next h => rw [if_neg (mt removable_iff.mpr h)]

def due (d : Deaths.Table) (q : Pos) (l : Labels) (r : Residual) :=
  r.castle || squares.any fun s => (live r q s).isSome &&
    decide (refCost d.mode (l s).origin < (l s).paid)

theorem due_iff : due d q l r=true ↔ Outstanding d r q l := by
  simp only [due,Outstanding,Active,Bool.or_eq_true,List.any_eq_true,present,
    Bool.and_eq_true,decide_eq_true_eq]
  exact or_congr_right
    ⟨fun ⟨s,_,⟨z,h⟩,active⟩ => ⟨s,z,h,active⟩,fun ⟨s,z,h,active⟩ => ⟨s,h.1,⟨z,h⟩,active⟩⟩

def trial (d : Deaths.Table) (q : Pos) (l : Labels) (order : List Sq) : Nat → Residual → Bool
  | 0,w => !(due d q l w)
  | n+1,w =>
    let before := pre d q l w
    let next := scanList d q l order before
    if ¬due d q l next then true
    else if Deaths.size next=Deaths.size before then false
    else trial d q l order n next

theorem trial_eq (order : List Sq) (n : Nat) : trial d q l order n r=test d q l order n r := by
  induction n generalizing r with
  | zero =>
    rw [trial,test]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,←due_iff,Bool.not_eq_true',Bool.not_eq_true]
  | succ n ih =>
    rw [trial,test]

    rw [scanList_eq,ih]
    split
    · next h => rw [if_pos (mt due_iff.mpr h)]
    · next h => rw [if_neg (mt (mt due_iff.mp) h)]

#print axioms trial_eq
end Chess.Cpp.Victim.Exec.Fast.Peel
