import Stalemate.Search.Victims.DeathMetric

/-! Opening cases used by the credit reservation in capture.h.
    The finite test also carries the ledger after White's first move. -/
namespace Chess.Cpp.Victim
open Kind Ledger Groups

def Opener (a : Sq) : Prop := a.2=6 ∨ a=(1,7) ∨ a=(6,7)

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


private def checkFirst (p : Pos) (l : Labels) (m : Move) (_ : Pos) : Bool :=
  let k := asKind p m.src
  let a := (l m.src).origin
  decide ((a.2=6 ∨ a=(1,7) ∨ a=(6,7)) ∧ p.turn=black ∧
    p.board (victim p k m)=none)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem first_checked :
    allInitial darkStart (checkFirst darkStart birth)=true ∧
    allInitial start (fun n p => allInitial p
      (checkFirst p (record 5 start birth (asKind start n.src) n)))=true := by
  decide +kernel

def First (p : Pos) (l : Labels) :=
  (p=darkStart ∧ l=birth) ∨ ∃ n k, allowed start k n=true ∧
    p=after start k n ∧ l=record 5 start birth k n

theorem first_action {p : Pos} {l : Labels} {k : Kind} {m : Move}
    (first : First p l) (ok : allowed p k m=true) :
    Opener (l m.src).origin ∧ p.turn=black ∧ p.board (victim p k m)=none := by
  have step : move? p m = some (after p k m) := step_iff.mpr ⟨k,ok,rfl⟩
  have checked : checkFirst p l m (after p k m)=true := by
    rcases first with ⟨rfl,rfl⟩|⟨n,j,good,rfl,rfl⟩
    · exact allInitial_sound first_checked.1 step
    · have openStep : move? start n = some (after start j n) := step_iff.mpr ⟨j,good,rfl⟩
      have afterFirst := allInitial_sound first_checked.2 openStep
      rw [mover good] at afterFirst
      exact allInitial_sound afterFirst step
  simpa only [checkFirst,mover ok,decide_eq_true_eq,Opener] using checked

#print axioms first_action
end Chess.Cpp.Victim
