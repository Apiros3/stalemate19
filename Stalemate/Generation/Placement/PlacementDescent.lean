import Stalemate.Constructive.Lists
import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Placement.PlacementPieces

namespace Chess.Generator.Cpp
open Kind Ledger PawnPath Endpoint Reconstruct Branch
noncomputable section

variable {q : Pos} {l : Labels} {cs : Option Bool} {allDrops : Nat}
    {n : Node q} {s : State} {k i t : Sq} {z : Kind}

theorem singleton (ht : t ∈ squares) : count (fun u => u=t) = 1 := by
  have zero : total (fun _ => 0) = 0 := by decide +kernel
  have eq : count (fun u => u=t) = total (fun _ => 0) - 0 + flag (t=t) :=
    replace_sum (f:=fun _ => 0) (g:=fun u => flag (u=t)) squares_once ht
      (by intro u ne; simp [flag,ne])
  simpa [zero,flag] using eq

theorem count_remove (ht : t ∈ squares) (p u : Mask) [DecidablePred p] [DecidablePred u]
    (sub : ∀ a, p a → a≠t → u a) : count p ≤ count u + 1 := by
  rw [←singleton ht]
  apply count_union
  intro a _ e; by_cases same : a=t
  · exact .inr same
  · exact .inl (sub a e same)

theorem Passes.slack (p : Passes s allDrops) : 0 ≤ s.slack := by
  have h := p.lost
  have r := p.req
  unfold State.m at h r; unfold State.slack; arith

theorem Passes.afford (ht : t ∈ squares) (hi : i ∈ s.act) (cost : fare cs i t ≤ s.w)
    (p : Passes (s.put cs k i t) allDrops) :
    (fare cs i t : Int) ≤ min (s.w:Int) (s.slack+1) ∧
    (s.put cs k i t).r ≤ min ((s.w:Int)-fare cs i t) (s.a-1) := by
  have prev : s.r ≤ (s.put cs k i t).r + 1 :=
    count_remove ht _ _ (by intro a ha ne; exact .inl ⟨ha,ne⟩)
  have size := List.length_pos_of_mem hi
  have r := p.req
  have h := p.lost
  simp only [State.slack,State.m,State.a,State.put,List.finite_length_erase_of_mem hi] at r h prev ⊢
  arith

structure Ready (q : Pos) (l : Labels) (cs : Option Bool) (s : State) : Prop where
  witness : ∃ n : Node q, Matches l cs s n
  done : s.finish
  empty : ∀ t, ¬s.req t
  all : ∀ t ∈ squares, Friendly q t → s.occ t
  exactFields : s.output = field q l

theorem Matches.ready (f : Matches l cs s n) (v : Real q l cs allDrops) (last : s.finish) :
    Ready q l cs s := by
  have done : Finished n := by
    simpa only [Finished,State.finish,f.act,f.money] using last
  have completed := f.faithful.complete v.mate v.ok v.share officerDistance_admissible done
  have all : ∀ t ∈ squares, Friendly q t → s.occ t := by rw [f.occ]; exact completed.1
  refine ⟨⟨n,f⟩,last,?_,all,?_⟩
  · intro t req
    obtain ⟨on,own,free⟩ := f.required t req
    exact free (all t on own)
  · funext i; unfold State.output; split
    · next a => exact (missing (completed.2.1 i (f.act ▸ a))).symm
    · next b => exact f.assigned _ b

/-- Every matching placement reaches an endpos call with exactly the
true output signature. The proof follows the C++ least-bit policy and
checks all four cuts, slack+1, the distance limit and the child count. -/
theorem Matches.descent (f : Matches l cs s n) (v : Real q l cs allDrops) :
    ∃ r, Pieces cs (q.royal white) allDrops s r ∧ Ready q l cs r := by
  suffices gen : ∀ fuel, s.act.length ≤ fuel →
      ∃ r, Pieces cs (q.royal white) allDrops s r ∧ Ready q l cs r from gen _ (Nat.le_refl _)
  intro fuel
  induction fuel generalizing s n with
  | zero =>
    intro length
    have last : s.finish := .inl (List.length_eq_zero_iff.mp (by arith))
    have ready := f.ready v last
    exact ⟨s,.stop last ready.empty,ready⟩
  | succ fuel ih =>
    intro length
    by_cases done : s.finish
    · have ready := f.ready v done
      exact ⟨s,.stop done ready.empty,ready⟩
    have cuts := f.passes v
    have pick : ∀ t ∈ squares, Friendly q t → ¬s.occ t →
        ((s.pick=none ∧ s.act.head?=some (l t).origin) ∨ s.pick=some t) →
        ∃ r, Pieces cs (q.royal white) allDrops s r ∧ Ready q l cs r := by
      rintro t ht ⟨z,here⟩ free order
      obtain ⟨hi,away,cost,next⟩ := f.put v ht here free
      have small : (s.put cs (q.royal white) (l t).origin t).act.length ≤ fuel := by
        simp only [State.put,List.finite_length_erase_of_mem hi]; arith
      obtain ⟨afford,fits⟩ := Passes.afford ht hi cost (next.passes v)
      obtain ⟨r,tail,last⟩ := ih next small
      exact ⟨r,.place done cuts cuts.slack hi order ht free away afford fits tail,last⟩
    cases e : s.pick with
    | some t =>
      have req : s.req t := of_decide_eq_true
        (List.find?_some (l:=bitOrder) (p:=fun a => decide (s.req a)) e)
      obtain ⟨ht,own,free⟩ := f.required t req
      exact pick t ht own free (.inr e)
    | none =>
      cases a : s.act with
      | nil => exact (done (.inl a)).elim
      | cons i tail =>
        have hi : i ∈ s.act := by simp [a]
        have head : s.act.head?=some i := by simp [a]
        letI : Decidable (Pending q l i) := by unfold Pending; infer_instance
        by_cases pending : Pending q l i
        · obtain ⟨t,ht,own,rfl⟩ := pending
          have free : ¬s.occ t := by
            rw [f.occ]; exact (f.faithful.waiting _ ht own).mp (f.act ▸ hi)
          exact pick t ht own free (.inl ⟨e,head⟩)
        · have small : (s.drop i).act.length ≤ fuel := by
            simp only [State.drop,List.finite_length_erase_of_mem hi]; arith
          obtain ⟨r,tail',last⟩ := ih (f.drop hi pending) small
          exact ⟨r,.lost done cuts e head tail',last⟩

#print axioms Matches.descent
end
end Chess.Generator.Cpp
