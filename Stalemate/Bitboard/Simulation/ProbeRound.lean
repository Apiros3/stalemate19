import Stalemate.Bitboard.Simulation.ProbeNumbers
import Stalemate.Bitboard.Identity.IdentityOwed
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp BitSearch.Fast
set_option maxHeartbeats 1400000
set_option maxRecDepth 120000
variable {cfg : Config} {x : Frame} {n : Node} {r : Chess.Cpp.Config}
  {v : Chess.Cpp.MemoDFS.Victim} {a : BitSearch.Acc} {cap sp : Nat}

def MateTest (cfg : Config) (r : Chess.Cpp.Config) :=
  ∀ x n v, History cfg r x n → Aligned r x n v → n.p.turn=white → terminal cfg x=stale n.p

def Numbers (cfg : Config) (r : Chess.Cpp.Config) :=
  ∀ x n v, History cfg r x n → Aligned r x n v →
    0 ≤ n.slack → dNeed r n ≤ n.w → 0 ≤ n.doomed → owed r n ≤ n.a →
    timeLeft n=true →
    let sp := spare n (dNeed r n)
    Counts (summary cfg x sp (n.a-owed r n)) (Chess.Cpp.masks r n (owed r n) sp)

def Pairs (cfg : Config) (r : Chess.Cpp.Config) :=
  ∀ x n v ex sp tests, History cfg r x n → Aligned r x n v →
    Chess.Cpp.inspect r n=.branch ex sp tests →
    let dst := endMask (summary cfg x sp (n.a-owed r n)) x sp (n.a-owed r n)
    Paired (Corresponds cfg x n ex sp)
      (Correct.children ⟨cfg,false,0⟩ x ex sp (startMask cfg x ex) dst)
      (Chess.Cpp.children r n ex sp tests)

theorem sameDone (h : Aligned r x n v) (term : n.p.turn=white → terminal cfg x=stale n.p)
    (cap d : Nat) :
    (x.c==0 && cap==0 && d==0 && terminal cfg x) = done n cap d := by
  cases ht : n.p.turn with
  | false => simp [h.color,ht,done]
  | true => apply Bool.eq_iff_iff.mpr; simp [h.color,ht,done,term ht,beq_iff_eq]

theorem sameClock (h : Aligned r x n v) :
    ((x.c==0 && x.w==0) || (x.c==1 && x.a==0)) = !timeLeft n := by
  cases ht : n.p.turn <;> apply Bool.eq_iff_iff.mpr <;>
    simp [h.color,h.w,h.a,ht,timeLeft] <;> omega

theorem round_ok (head : Header cfg r) (rates : Rates cfg r.tg)
    (home : pop cfg.home=r.homeSq.length)
    (mate : MateTest cfg r) (numbers : Numbers cfg r) (pairs : Pairs cfg r) :
    Round cfg r := by
  intro x n v path h s w d a _
  have owedEq := h.owed_eq home
  have travel := charge h head rates
  have time := sameClock h
  have term := sameDone h (mate x n v path h)
  have normalize : expected cfg x a =
      if n.a < owed r n then Gate.stop (bump a) else
      if done n (owed r n) (dNeed r n) then Gate.stop {bump a with status:=1} else
      if timeLeft n then deck cfg x (n.w-dNeed r n) (spare n (dNeed r n)) (n.a-owed r n) (bump a)
      else Gate.stop (bump a) := by
    unfold expected
    rw [time]
    simp only [travel,owedEq,time,h.slack,h.dom,h.w,h.a,term,Bool.or_eq_true,decide_eq_true_eq,
      Int.not_lt.mpr s,Int.not_lt.mpr d,Nat.not_lt.mpr w,if_false,false_or,gt_iff_lt]
    cases timeLeft n <;> simp [spare]
  generalize eq : Chess.Cpp.inspect r n = result
  have form := eq
  simp only [Chess.Cpp.inspect,Int.not_lt.mpr s,Int.not_lt.mpr d,Nat.not_lt.mpr w,if_false,
    false_or] at form
  by_cases hc : n.a < owed r n
  · rw [if_pos hc] at form
    rw [←form]
    exact (expected_eq cfg x a).trans (normalize.trans (if_pos hc))
  rw [if_neg hc] at form normalize
  by_cases yes : done n (owed r n) (dNeed r n)=true
  · rw [if_pos yes] at form normalize
    rw [←form]
    exact (expected_eq cfg x a).trans normalize
  rw [if_neg yes] at form normalize
  by_cases active : timeLeft n=true
  · rw [if_pos active] at form normalize
    have test := numbers _ _ _ path h s w d (Nat.le_of_not_gt hc) active
    have law := pass_iff test h.a (Nat.le_of_not_gt hc)
    rw [deck_eq] at normalize
    dsimp only at normalize form
    split at form
    · next go =>
      rw [if_pos (law.mpr go)] at normalize
      rw [←form]
      exact ⟨_,_,(expected_eq _ _ _).trans normalize,pairs x n v _ _ _ path h (eq.trans form.symm)⟩
    · next stop =>
      rw [if_neg (mt law.mp stop)] at normalize
      rw [←form]
      exact (expected_eq _ _ _).trans normalize
  · rw [if_neg active] at form normalize
    rw [←form]
    exact (expected_eq _ _ _).trans normalize

#print axioms round_ok
end BitSearch.Correct.Physical
