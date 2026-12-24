import Stalemate.Search.Victims.VictimGrid

/-! All quantified tests in the reverse scan have finite domains. -/
namespace Chess.Cpp.Victim.Exec
open Ledger Deaths Survivor Kind
attribute [local irreducible] levels

open scoped Deaths.FiniteTests

variable (d : Deaths.Table) (ex : Sq → Bool) (q : Pos) (l : Labels) (r : Residual)

def label : Labels := fun s =>
  let a := (l s).origin
  let k := refCost d.mode a
  if ∃ z, Held r q s z then
    { l s with paid := if Moving d ex a s then max (k+1) (l s).paid else min k (l s).paid }
  else l s

theorem label_eq : label d ex q l r=Survivor.mark d ex q l r := rfl

def pre := if PeelCastle d r q l then stripPair r d l else r

theorem pre_eq : pre d q l r=prepare d q l r := rfl

def pass : List Sq → Residual → Residual
  | [],w => w
  | s::xs,w => if CanRemove d q l w s then pass xs (removeAt w s) else pass xs w

theorem pass_eq (xs : List Sq) : pass d q l xs r=Deaths.scan d q l xs r := by
  induction xs generalizing r with
  | nil => rfl
  | cons s xs ih =>
    rw [pass,Deaths.scan]
    split <;> exact ih _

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
  | zero => rfl
  | succ n ih =>
    simp only [test,trySet,pre_eq,pass_eq,ih]

#print axioms test_eq
end Chess.Cpp.Victim.Exec
