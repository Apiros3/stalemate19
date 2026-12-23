import VFastGrid

/-! All quantified tests in the reverse scan have finite domains. -/
namespace Chess.Cpp.Victim.Exec
open Ledger Deaths Survivor Kind
attribute [local irreducible] levels

local instance (p : Kind → Prop) [DecidablePred p] : Decidable (∃ k, p k) :=
  decidable_of_iff (∃ k ∈ Routes.kinds, p k)
    ⟨fun ⟨k,_,h⟩ => ⟨k,h⟩,fun ⟨k,h⟩ => ⟨k,kind_mem k,h⟩⟩

local instance (p : Kind → Prop) [DecidablePred p] : Decidable (∀ k, p k) :=
  decidable_of_iff (∀ k ∈ Routes.kinds, p k)
    ⟨fun h k => h k (kind_mem k),fun h k _ => h k⟩

local instance (r : Residual) (q : Pos) (s : Sq) (z : Kind) :
    Decidable (Held r q s z) := by unfold Held; infer_instance
local instance (r : Residual) (q : Pos) (s : Sq) :
    Decidable (NoMan r q s) := by unfold NoMan; infer_instance
local instance (d : Deaths.Table) (l : Labels) (s : Sq) :
    Decidable (Active d l s) := by unfold Active; infer_instance
local instance (z : Kind) (s t : Sq) :
    Decidable (OfficerStep z s t) := by unfold OfficerStep; infer_instance
local instance (z : Kind) (s t : Sq) :
    Decidable (CanTravel z s t) := by unfold CanTravel; infer_instance
local instance (d : Deaths.Table) (r : Residual) (q : Pos) (a : Sq) (z : Kind) (t : Sq) :
    Decidable (Predecessor d r q a z t) := by
  unfold Predecessor; infer_instance
local instance (d : Deaths.Table) (q : Pos) (l : Labels) (r : Residual) (s : Sq) :
    Decidable (CanRemove d q l r s) := by unfold CanRemove; infer_instance
local instance (cs : Option Bool) (s : Sq) :
    Decidable (Strip cs s) := by unfold Strip; infer_instance
local instance (d : Deaths.Table) (r : Residual) (q : Pos) (l : Labels) :
    Decidable (PeelCastle d r q l) :=
  decidable_of_iff (r.castle=true ∧ ∀ s∈squares, ∀ z, Held r q s z →
      (involved d.mode (l s).origin=true ∧ s=refSquare d.mode (l s).origin ∧
       ¬Active d l s) ∨ (involved d.mode (l s).origin=false ∧ ¬Strip d.mode s))
    ⟨fun ⟨b,h⟩ => ⟨b,fun s z y => h s y.1 z y⟩,fun ⟨b,h⟩ => ⟨b,fun s _ => h s⟩⟩
local instance (d : Deaths.Table) (r : Residual) (q : Pos) (l : Labels) :
    Decidable (Outstanding d r q l) :=
  decidable_of_iff (r.castle=true ∨ ∃ s∈squares, ∃ z, Held r q s z ∧ Active d l s)
    ⟨fun h => h.imp_right (fun ⟨s,_,rem⟩ => ⟨s,rem⟩),
      fun h => h.imp_right (fun ⟨s,z,y,a⟩ => ⟨s,y.1,z,y,a⟩)⟩
local instance (d : Deaths.Table) (ex : Sq → Bool) (a s : Sq) :
    Decidable (Moving d ex a s) := by unfold Moving; infer_instance

variable (d : Deaths.Table) (ex : Sq → Bool) (q : Pos) (l : Labels) (r : Residual)

def label : Labels := fun s =>
  let a := (l s).origin
  let k := refCost d.mode a
  if ∃ z, Held r q s z then
    { l s with paid := if Moving d ex a s then max (k+1) (l s).paid else min k (l s).paid }
  else l s

theorem label_eq : label d ex q l r=Survivor.mark d ex q l r := by
  funext s
  unfold label Survivor.mark
  dsimp only
  by_cases h : ∃ z, Held r q s z
  · rw [if_pos h,if_pos h]
    by_cases g : Moving d ex (l s).origin s
    · rw [if_pos g,if_pos g]
    · rw [if_neg g,if_neg g]
  · rw [if_neg h,if_neg h]

def pre := if PeelCastle d r q l then stripPair r d l else r

theorem pre_eq : pre d q l r=prepare d q l r := by
  unfold pre prepare
  by_cases h : PeelCastle d r q l
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]

def pass : List Sq → Residual → Residual
  | [],w => w
  | s::xs,w => if CanRemove d q l w s then pass xs (removeAt w s) else pass xs w

theorem pass_eq (xs : List Sq) : pass d q l xs r=Deaths.scan d q l xs r := by
  induction xs generalizing r with
  | nil => rfl
  | cons s xs ih =>
    rw [pass,Deaths.scan]
    by_cases h : CanRemove d q l r s
    · rw [if_pos h,if_pos h,ih]
    · rw [if_neg h,if_neg h,ih]

def test (order : List Sq) : Nat → Residual → Bool
  | 0,w => decide (¬Outstanding d w q l)
  | n+1,w =>
    let before := pre d q l w
    let next := pass d q l order before
    if ¬Outstanding d next q l then true
    else if Deaths.size next=Deaths.size before then false
    else test order n next

theorem test_eq (order : List Sq) (n : Nat) :
    test d q l order n r=trySet d q l order n r := by
  induction n generalizing r with
  | zero =>
    rw [test,trySet]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
  | succ n ih =>
    simp only [test,trySet,pre_eq,pass_eq,ih]
    split <;> rfl

#print axioms test_eq
end Chess.Cpp.Victim.Exec
