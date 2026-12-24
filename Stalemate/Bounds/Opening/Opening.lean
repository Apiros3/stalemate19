import Stalemate.Chess.Geometry

namespace Chess
open Kind

/-! The first move of each side. Overapproximate the legal moves by ignoring
    self-check. Check that no candidate pawn reaches its promotion rank. -/
private def allNext (p : Pos) (test : Pos → Bool) : Bool :=
  squares.all fun src => match p.board src with
    | none => true
    | some (c,k) => if c = p.turn then
      squares.all fun dst =>
        if canLand p dst && pseudo p k ⟨src,dst,queen⟩ then
          if promotes p.turn k dst then false
          else test (after p k ⟨src,dst,queen⟩)
        else true
      else true

private theorem allNext_sound {p q : Pos} {m : Move} {test : Pos → Bool}
    (h : allNext p test = true) (step : move? p m = some q) : test q = true := by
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

private def offsetOK (q : Pos) : Bool :=
  decide (q.royal white = (4,back white) ∧ q.royal black = (4,back black)) &&
  squares.all fun a => match q.board a with
  | none => true
  | some (d,k) => decide ((k = king → a = (4,back d)) ∧
      (k=rook ∨ k=bishop ∨ k=queen → a.2=back d))

private theorem offsetOK_sound {q : Pos} (h : offsetOK q = true) (c : Side) :
    q.royal c = (4,back c) ∧
    (∀ a ∈ squares, ∀ k, q.board a = some (c,k) → k = king → a = (4,back c)) ∧
    (∀ a ∈ squares, ∀ d k, q.board a = some (d,k) → d ≠ c →
      (k=rook ∨ k=bishop ∨ k=queen) → a.2 = back (!c)) := by
  obtain ⟨fixed,check⟩ := (Bool.and_eq_true ..).mp h
  refine ⟨?_,?_,?_⟩
  · cases c
    · exact (of_decide_eq_true fixed).2
    · exact (of_decide_eq_true fixed).1
  · intro a ha k occ
    have ok := List.all_eq_true.mp check a ha
    rw [occ] at ok
    exact (of_decide_eq_true ok).1
  · intro a ha d k occ ne slide
    have ok := List.all_eq_true.mp check a ha
    rw [occ] at ok
    have eq : d = !c := by cases d <;> cases c <;> simp_all
    rw [←eq]
    exact (of_decide_eq_true ok).2 slide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem initial_two : allNext start (fun p => allNext p fun q =>
    decide ((files.filter (ready q.board white)).length ≥ 7 ∧
      (files.filter (ready q.board black)).length ≥ 7) && offsetOK q) = true := by
  decide +kernel

theorem opener {m n : Move} {p q : Pos} (h : move? start m = some p)
    (g : move? p n = some q) (c : Side) : (files.filter (ready q.board c)).length ≥ 7 := by
  have hh := of_decide_eq_true ((Bool.and_eq_true ..).mp
    (allNext_sound (allNext_sound initial_two h) g)).1
  cases c
  · exact hh.2
  · exact hh.1

theorem opener_extra {m n : Move} {p q : Pos} (h : move? start m = some p)
    (g : move? p n = some q) (c : Side) :
    q.royal c = (4,back c) ∧
    (∀ a ∈ squares, ∀ k, q.board a = some (c,k) → k = king → a = (4,back c)) ∧
    (∀ a ∈ squares, ∀ d k, q.board a = some (d,k) → d ≠ c →
      (k=rook ∨ k=bishop ∨ k=queen) → a.2 = back (!c)) :=
  offsetOK_sound ((Bool.and_eq_true ..).mp (allNext_sound (allNext_sound initial_two h) g)).2 c

end Chess
