import Stalemate.Bounds.Travel.BlackMoves
namespace Chess.Routes
open Kind Ledger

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

/-- An exact list of destination and arriving-kind pairs, without any
    prior assumption which color moved first in the normalized game. -/
def openingPairs : List (Kind × Sq) :=
  (files.flatMap fun x => [(pawn,(x,4)),(pawn,(x,5))]) ++
  [(knight,(0,5)),(knight,(2,5)),(knight,(5,5)),(knight,(7,5))]

def openingCheck (v : Potential) :=
  openingPairs.all fun z => decide (v z.1 z.2 = 0)

private def firstOK (p : Pos) (m : Move) (_ : Pos) : Bool :=
  let k := ((p.board m.src).getD (true,king)).2
  decide ((bornKind p k m,m.dst) ∈ openingPairs)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem first_check : allInitial darkStart (firstOK darkStart) = true ∧
    allInitial start (fun _ p => allInitial p (firstOK p)) = true := by
  decide +kernel

theorem opening_member {p : Pos} {k : Kind} {m : Move}
    (first : p=darkStart ∨ ∃ n, move? start n = some p) (ok : allowed p k m=true) :
    (bornKind p k m,m.dst) ∈ openingPairs := by
  have step : move? p m = some (after p k m) := step_iff.mpr ⟨k,ok,rfl⟩
  have opener : firstOK p m (after p k m)=true := by
    rcases first with rfl|⟨n,run⟩
    · exact allInitial_sound first_check.1 step
    · exact allInitial_sound (allInitial_sound first_check.2 run) step
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
  have src := ok.1.1.1.1.2
  simpa [firstOK,src] using opener

theorem opening_price {v : Potential} {p : Pos} {k : Kind} {m : Move}
    (cert : openingCheck v=true)
    (first : p=darkStart ∨ ∃ n, move? start n = some p) (ok : allowed p k m=true) :
    v (bornKind p k m) m.dst = 0 :=
  of_decide_eq_true (List.all_eq_true.mp cert _ (opening_member first ok))

#print axioms opening_price
end Chess.Routes
