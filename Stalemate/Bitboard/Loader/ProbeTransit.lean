import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Loader.ProbeCastles
/-! The bitboard tests the transit square before the king is moved.
    A newly exposed enemy ray through the original square would already
    have attacked the king there. -/
namespace BitSearch.Correct.Physical.Fort
open Chess Chess.Kind
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

def startSq (d : Side) : Sq := (4,back d)
def finishSq (d : Side) (sh : Bool) : Sq := (if sh then 6 else 2,back d)
def action (d : Side) (sh : Bool) : Chess.Move := ⟨startSq d,finishSq d sh,queen⟩

theorem start_mem (d : Side) : startSq d∈squares := by cases d <;> decide
theorem finish_mem (d : Side) (sh : Bool) : finishSq d sh∈squares := by cases d <;> cases sh <;> decide
theorem transit_mem (d : Side) (sh : Bool) : transit d sh∈squares := by cases d <;> cases sh <;> decide

theorem clear_dest {p : Chess.Board} {d : Side} {sh : Bool}
    (h : clear p (startSq d) (corner d sh)=true) : p (finishSq d sh)=none :=
  (clear_iff ..).mp h _ (finish_mem d sh) (by cases d <;> cases sh <;> decide)

private theorem line_facts {a : Sq} {d : Side} {sh : Bool}
    (h : between a (transit d sh) (startSq d)=true) :
    a ≠ startSq d ∧ orth a (startSq d)=true ∧ diag a (transit d sh)=false ∧
    (∀ u, between a (startSq d) u=true → u≠startSq d ∧ between a (transit d sh) u=true) := by
  have rank : a.2=back d := by
    cases sh <;> simp [between,startSq,transit,mid] at h <;> arith
  have flat (u : Sq) (x : Nat) :
      between a (x,back d) u=true ↔ u.2=back d ∧ mid a.1 x u.1 := by
    simp only [between,rank,decide_eq_true_eq,Chess.mid]
    constructor
    · rintro (q|q|q|q) <;> arith
    · exact fun q => .inr (.inl ⟨trivial,q⟩)
  change between a (if sh then 5 else 3,back d) (4,back d)=true at h
  have start := ((flat ..).mp h).2
  unfold Chess.mid at start
  have ne : a.1≠4 := by arith
  refine ⟨fun eq => ne (congrArg Prod.fst eq),decide_eq_true (.inr rank),?_,?_⟩
  · simp only [diag,transit,rank,decide_eq_false_iff_not]
    arith
  · intro u mid
    obtain ⟨eq,span⟩ := (flat ..).mp mid
    unfold Chess.mid at span
    refine ⟨fun e => ?_,(flat ..).mpr ⟨eq,?_⟩⟩
    · subst u;simp [startSq] at span
    · unfold Chess.mid;arith

private theorem expose {b : Chess.Board} {d who : Side} {sh : Bool} {a : Sq} {k : Kind}
    (h : between a (transit d sh) (startSq d)=true)
    (att : attacks (shift b (startSq d) (transit d sh) (d,king)) who k a (transit d sh)=true)
    (old : attacks b who k a (transit d sh)≠true) : attacks b who k a (startSq d)=true := by
  obtain ⟨ne,rank,nonDiag,sub⟩ := line_facts h
  have ray := (moved_off_line att old).1
  have openLine : clear b a (startSq d)=true := by
    apply (clear_iff ..).mpr
    intro u hu mid
    obtain ⟨ne',mid'⟩ := sub u mid
    have free := (clear_iff ..).mp ray u hu mid'
    unfold shift at free
    split at free
    · contradiction
    · exact free
  cases k <;> first | exact False.elim (old att) | simp [attacks,rank,nonDiag,ne,openLine] at att ⊢

theorem transit_attack {b : Chess.Board} {d : Side} (sh : Bool)
    (kingAt : b (startSq d)=some (d,king))
    (safe : attacked b d (startSq d)=false) :
    attacked b d (transit d sh)=attacked (shift b (startSq d) (transit d sh) (d,king)) d (transit d sh) := by
  apply Bool.eq_iff_iff.mpr
  rw [attack_iff,attack_iff]
  constructor
  · rintro ⟨a,ha,z,k,occ,enemy,att⟩
    have different : a ≠ transit d sh := of_decide_eq_true (Bool.and_eq_true_iff.mp att).1
    have off : a ≠ startSq d := by intro e;rw [e,kingAt] at occ;simp_all
    refine ⟨a,ha,z,k,by simp [shift,different,off,occ],enemy,?_⟩
    apply Decidable.byContradiction
    intro bad
    obtain ⟨ray,closed⟩ := moved_off_line att bad
    apply closed
    apply (clear_iff ..).mpr
    intro u hu mid
    have away : u≠transit d sh := by
      intro e
      subst u
      simp only [between,Chess.mid,decide_eq_true_eq] at mid
      arith
    simp only [shift,if_neg away,(clear_iff ..).mp ray u hu mid,ite_self]
  · rintro ⟨a,ha,z,k,occ,enemy,att⟩
    have prev : b a=some (z,k) := by
      unfold shift at occ
      split at occ
      · simp_all
      · split at occ <;> first | assumption | contradiction
    refine ⟨a,ha,z,k,prev,enemy,?_⟩
    apply Decidable.byContradiction
    intro bad
    obtain ⟨ray,closed⟩ := moved_off_line att bad
    by_cases crosses : between a (transit d sh) (startSq d)=true
    · have danger := (attack_iff ..).mpr ⟨a,ha,z,k,prev,enemy,expose crosses att bad⟩
      rw [safe] at danger
      contradiction
    · apply closed
      apply (clear_iff ..).mpr
      intro u hu mid
      have free := (clear_iff ..).mp ray u hu mid
      unfold shift at free
      split at free
      · contradiction
      · split at free
        · subst u;contradiction
        · exact free

#print axioms transit_attack
end BitSearch.Correct.Physical.Fort
