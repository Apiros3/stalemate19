import Stalemate.Bounds.Opening.Guard

namespace Chess
open Kind

/-! The first move of each side. Overapproximate the legal moves by ignoring
    self-check. Check that no candidate pawn reaches its promotion rank. -/
private def secondAll (p : Pos) (test : Pos → Bool) : Bool :=
  squares.all fun src => match p.board src with
    | none => true
    | some (c,k) => if c = p.turn then
      squares.all fun dst =>
        if canLand p dst && pseudo p k ⟨src,dst,queen⟩ then
          if promotes p.turn k dst then false
          else test (after p k ⟨src,dst,queen⟩)
        else true
      else true

private theorem secondAll_sound {p q : Pos} {m : Move} {test : Pos → Bool}
    (h : secondAll p test = true) (step : move? p m = some q) : test q = true := by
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

private def guardOK (q : Pos) : Bool :=
  [0,7].all (fun x => [4,5,6].any (fun r => decide (q.board (x,r) = some (black,pawn)))) &&
  squares.all (fun a => match q.board a with
    | some (false,rook) => decide (a=(0,7) ∨ a=(7,7))
    | some (false,queen) => decide (a=(3,7))
    | _ => true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem open_guard : secondAll start (fun p => secondAll p guardOK) = true := by
  decide +kernel

theorem guard_open {m n : Move} {p q : Pos} (h : move? start m = some p)
    (g : move? p n = some q)
    (hs : ∀ a ∈ squares, ∀ d k, q.board a = some (d,k) → d ≠ white →
      (k=rook ∨ k=bishop ∨ k=queen) → a.2 = back (!white)) : Guard q := by
  obtain ⟨hh,all⟩ := (Bool.and_eq_true ..).mp (secondAll_sound (secondAll_sound open_guard h) g)
  constructor
  · intro x e
    obtain ⟨r,mem,hr⟩ := List.any_eq_true.mp (List.all_eq_true.mp hh x (by simp; exact e))
    simp at mem
    exact ⟨r,by omega,by omega,of_decide_eq_true hr⟩
  · intro a ha here
    have ok := List.all_eq_true.mp all a ha
    rw [here] at ok
    exact of_decide_eq_true ok
  · refine ⟨(3,7),?_⟩
    intro a ha here
    have ok := List.all_eq_true.mp all a ha
    rw [here] at ok
    exact of_decide_eq_true ok
  · intro a ha z occ slide
    exact .inl (hs a ha black z occ (by decide) slide)
end Chess
