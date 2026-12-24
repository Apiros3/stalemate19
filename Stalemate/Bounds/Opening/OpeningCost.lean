import Stalemate.Chess.MirrorStart

namespace Chess
open Kind

/-! The first move of each side. Overapproximate the legal moves by ignoring
    self-check. Check that no candidate pawn reaches its promotion rank. -/
private def allInitial (p : Pos) (test : Move → Pos → Bool) : Bool :=
  squares.all fun src => match p.board src with
    | none => true
    | some (c,k) => if c = p.turn then
      squares.all fun dst =>
        if canLand p dst && pseudo p k ⟨src,dst,queen⟩ then
          if promotes p.turn k dst then false
          else test ⟨src,dst,queen⟩ (after p k ⟨src,dst,queen⟩)
        else true
      else true

private theorem allInitial_sound {p q : Pos} {m : Move} {test : Move → Pos → Bool}
    (h : allInitial p test = true) (step : move? p m = some q) : test m q = true := by
  rcases m with ⟨s,t,prom⟩
  unfold move? at step
  split at step
  · rename_i c k hp
    split at step
    · rename_i ok
      simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,inside] at ok
      obtain ⟨⟨⟨⟨⟨⟨isin,isout⟩,src⟩,land⟩,pr⟩,ps⟩,_⟩ := ok
      have hv := List.all_eq_true.mp h s ((mem_squares s).mpr isin)
      change p.board s = some (p.turn,k) at src
      rw [src] at hv
      simp only [↓reduceIte] at hv
      have hw := List.all_eq_true.mp hv t ((mem_squares t).mpr isout)
      have pq : pseudo p k ⟨s,t,queen⟩ = true := ps
      change canLand p t = true at land
      simp only [pq,land,Bool.true_and,↓reduceIte] at hw
      split at hw
      · contradiction
      · rename_i no
        simp [no] at pr
        change prom = queen at pr
        subst prom
        cases step
        exact hw
    · contradiction
  · contradiction

private def firstOK (p : Pos) (m : Move) (_ : Pos) : Bool :=
  decide ((m.dst.2=4 ∨ m.dst.2=5) ∧ p.board m.dst=none ∧ takeEP p pawn m=false)

private theorem first_valid {p q : Pos} {m : Move} (h : firstOK p m q=true) :
    (m.dst.2=4 ∨ m.dst.2=5) ∧ p.board m.dst=none ∧ ∀ k, takeEP p k m=false := by
  obtain ⟨rank,empty,ep⟩ := of_decide_eq_true h
  refine ⟨rank,empty,?_⟩
  intro k
  cases k <;> simp [takeEP] at ep ⊢
  exact ep

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem first_check : allInitial darkStart (firstOK darkStart) = true ∧
    allInitial start (fun _ p => allInitial p (firstOK p)) = true := by
  decide +kernel

theorem dark_first {m : Move} {q : Pos} (s : move? darkStart m = some q) :
    (m.dst.2=4 ∨ m.dst.2=5) ∧ darkStart.board m.dst=none ∧ (∀ k, takeEP darkStart k m=false) :=
  first_valid (allInitial_sound first_check.1 s)

theorem light_reply {m n : Move} {p q : Pos} (f : move? start m = some p)
    (s : move? p n = some q) :
    (n.dst.2=4 ∨ n.dst.2=5) ∧ p.board n.dst=none ∧ (∀ k, takeEP p k n=false) :=
  first_valid (allInitial_sound (allInitial_sound first_check.2 f) s)

#print axioms dark_first
#print axioms light_reply
end Chess
