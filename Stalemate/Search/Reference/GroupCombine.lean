import Stalemate.Search.Reference.GroupFunding

/-! Compose the two independent sources of credits. -/
namespace Chess.Cpp
open Ledger Groups

theorem Assign.append {xs ys xs' ys' : List Nat} (a : Assign xs ys) (b : Assign xs' ys') :
    Assign (xs ++ xs') (ys ++ ys') := by
  induction a with
  | @nil surplus =>
    rw [List.nil_append]
    have weaken : ∀ {ps us}, Assign ps us → ∀ spare : List Nat, Assign ps (spare ++ us) := by
      intro ps us h
      induction h with
      | nil => intro; exact .nil
      | @use d ds u us rest perm price _ ih =>
        intro spare
        apply Assign.use _ price (ih spare)
        exact (perm.append_left spare).trans (List.perm_append_comm.trans
          (List.Perm.cons u List.perm_append_comm))
    exact weaken b surplus
  | @use d ds u us rest perm price _ ih =>
    rw [List.cons_append]
    exact Assign.use (perm.append_right _) price ih

theorem Assign.sameSupply (xs : List Nat) : Assign xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact Assign.use (.refl _) (Nat.le_refl _) ih

private theorem append_sum (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

variable {r : Config} {p q : Pos} {l out : Labels} {ms : List Move}
    {grp off supply : List Nat}

/-- Combine distinct live occupants with distinct offered men taken off the board. -/
theorem Priced.combine
    (base : r.pot.base + bank r p l ≤ (grp.sum : Int) + off.sum)
    (alive : Assign grp (squares.map (creditAt r q)))
    (assigned : Assign off supply)
    (offers : (supply.sum : Int) ≤ offersValue r p l ms) :
    Priced r p l ms q out := by
  refine ⟨grp ++ off,(squares.map (creditAt r q)) ++ supply,?_,?_,alive.append assigned⟩
  · simpa only [append_sum,Int.natCast_add] using base
  · rw [append_sum,Int.natCast_add,credit_total r q out]
    exact Int.add_le_add_left offers _

theorem Priced.of_sums
    (base : r.pot.base + bank r p l ≤ (grp.sum : Int) + off.sum)
    (alive : (grp.sum : Int) ≤ bank r q out)
    (offers : (off.sum : Int) ≤ offersValue r p l ms) :
    Priced r p l ms q out := by
  refine ⟨grp ++ off,grp ++ off,?_,?_,Assign.sameSupply _⟩
  · simpa only [append_sum,Int.natCast_add] using base
  · rw [append_sum,Int.natCast_add]
    exact Int.add_le_add alive offers

#print axioms Priced.combine
#print axioms Priced.of_sums
end Chess.Cpp
