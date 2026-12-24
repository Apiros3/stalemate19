import Stalemate.Constructive.Lists
import Stalemate.Search.Reference.SearchSlack
import Stalemate.Bounds.Groups.GroupSound

/-! Funding of final blocker and pin tasks from distinct live black men. -/
namespace Chess.Cpp
open Kind Ledger Groups

variable {r : Config} {q : Pos} {out : Labels} {gs : List Group}
  {s : Sq} {z : Kind} {u : Man}

def creditAt (r : Config) (q : Pos) (s : Sq) : Nat :=
  match q.board s with
  | some (false,k) => r.pot.val k s
  | _ => 0

theorem credit_total (r : Config) (q : Pos) (out : Labels) :
    ((squares.map (creditAt r q)).sum : Int)=bank r q out := by
  unfold bank stock
  induction squares with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih]
    cases e : q.board s with
    | none => simp [creditAt,e,unit]
    | some man => rcases man with ⟨c,z⟩; cases c <;> simp [creditAt,e,unit,wealth,black]

private theorem actual_square (valid : Valid 5 q.board out) (occ : q.board s=some u) :
    s ∈ squares := by
  have path := valid.path _ _ occ
  generalize h : out s = tag at path
  cases path with
  | initial home =>
    apply (mem_squares _).mpr
    simp only [start] at home
    split at home
    · contradiction
    · split at home <;> try contradiction
      all_goals simp_all <;> omega
  | moved _ ok => exact (side_data ok).2.1
  | @joint c sh label _ => cases c <;> cases sh <;> decide

private theorem paid_witness (prices : Group → Nat) (valid : Valid 5 q.board out)
    (fin : Finished q gs)
    (rates : ∀ g ∈ gs, ∀ s ∈ g.opt, ∀ z : Kind,
      (g.kind=none ∨ g.kind=some z ∨ z=queen) → prices g ≤ r.pot.val z s) :
    ∀ g ∈ gs, ∃ s ∈ squares, s ∈ g.opt ∧ prices g ≤ creditAt r q s := by
  intro g mem
  obtain ⟨t,eligible,settled⟩ := fin _ mem
  cases h : q.board t with
  | none => simp [fixed,h] at settled
  | some man =>
    rcases man with ⟨c,z⟩
    simp only [fixed,h,Option.any_some,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,
      Option.isNone_iff_eq_none] at settled
    obtain ⟨rfl,matchKind⟩ := settled
    have hi := rates g mem t eligible z (or_assoc.mp matchKind)
    refine ⟨_,actual_square valid h,eligible,?_⟩
    simpa [creditAt,h,black] using hi

private theorem still_available {α : Type} [BEq α] [LawfulBEq α] {a b : α} {l : List α}
    (ne : a ≠ b) (seen : a ∈ l) : a ∈ l.erase b := (List.finite_mem_erase_of_ne ne).mpr seen

/-- Assign one different live occupant to each group. Unused squares are
    allowed and no optimality assumption about prices is needed. -/
theorem group_assignment (prices : Group → Nat) (valid : Valid 5 q.board out)
    (apart : gs.Pairwise disjoint) (fin : Finished q gs)
    (rates : ∀ g ∈ gs, ∀ s ∈ g.opt, ∀ z : Kind,
      (g.kind=none ∨ g.kind=some z ∨ z=queen) → prices g ≤ r.pot.val z s) :
    Assign (gs.map prices) (squares.map (creditAt r q)) := by
  have service := paid_witness prices valid fin rates
  clear fin rates
  generalize h : squares=pool at service ⊢
  clear h
  induction gs generalizing pool with
  | nil => exact .nil
  | cons g gs ih =>
    obtain ⟨s,live,opt,paid⟩ := service _ List.mem_cons_self
    obtain ⟨separate,rest⟩ := List.pairwise_cons.mp apart
    have perm := (List.finite_perm_cons_erase live).map (creditAt r q)
    rw [List.map_cons] at perm ⊢
    apply Assign.use perm paid
    apply ih rest
    intro group here
    obtain ⟨t,seen,eligible,charge⟩ := service group (List.mem_cons_of_mem _ here)
    have ne : t≠s := by intro eq; subst t; exact separate group here _ opt eligible
    exact ⟨t,still_available ne seen,eligible,charge⟩

theorem group_funding (prices : Group → Nat) (valid : Valid 5 q.board out)
    (apart : gs.Pairwise disjoint) (fin : Finished q gs)
    (rates : ∀ g ∈ gs, ∀ s ∈ g.opt, ∀ z : Kind,
      (g.kind=none ∨ g.kind=some z ∨ z=queen) → prices g ≤ r.pot.val z s) :
    ((gs.map prices).sum : Int) ≤ bank r q out := by
  rw [←credit_total]
  exact Int.ofNat_le.mpr (group_assignment prices valid apart fin rates).funded

#print axioms group_assignment
#print axioms group_funding
end Chess.Cpp
