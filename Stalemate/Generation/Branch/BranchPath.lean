import Stalemate.Generation.Branch.BranchRule

namespace Chess.Branch
open Ledger Endpoint
variable {q : Pos} {l : Labels} {roof W B : Nat} {cs : Option Bool}
  {d : Table} {n : Node q} {gate : Node q → Prop}

/-- Successful descent under a user-supplied pruning predicate.
The leaf and every intermediate call must pass the predicate. -/
inductive Trail (cs : Option Bool) (d : Table) (l : Labels) (gate : Node q → Prop) :
    Node q → Nat → Prop
  | leaf {n : Node q} (ok : gate n) (done : Finished n) (all : Complete n l) :
      Trail cs d l gate n 0
  | step {n u : Node q} {k : Nat} (ok : gate n) (edge : Child cs d n u)
      (tail : Trail cs d l gate u k) : Trail cs d l gate n (k+1)

/-- The branching policy admits a bounded descent through all safe cuts.
The induction is on the active count, not a chess game search. -/
theorem Faithful.path (f : Faithful n l cs d W) (h : Terminal q)
    (b : Bounds roof q.board l W B) (sh : Shared cs q l) (ad : Admissible d)
    (safe : ∀ u : Node q, Faithful u l cs d W → gate u) :
    ∃ k ≤ n.active.length, Trail cs d l gate n k := by
  suffices general : ∀ fuel, n.active.length ≤ fuel →
      ∃ k ≤ fuel, Trail cs d l gate n k from general _ (Nat.le_refl _)
  intro fuel
  induction fuel generalizing n with
  | zero =>
    intro length
    have done : Finished n := .inl (List.length_eq_zero_iff.mp (by omega))
    exact ⟨0,Nat.le_refl _,.leaf (safe n f) done (f.complete h b sh ad done)⟩
  | succ fuel ih =>
    intro length
    letI : Decidable (Finished n) := by unfold Finished; infer_instance
    by_cases done : Finished n
    · exact ⟨0,Nat.zero_le _,.leaf (safe n f) done (f.complete h b sh ad done)⟩
    obtain ⟨u,edge,next,lt⟩ := f.next h b sh ad done
    obtain ⟨k,lim,tail⟩ := ih next (by omega)
    exact ⟨k+1,by omega,.step (safe n f) edge tail⟩

#print axioms Faithful.path
end Chess.Branch
