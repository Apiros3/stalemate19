import Stalemate.Constructive.Bits
import Stalemate.Bitboard.Traversal.BitMove
import Stalemate.Bitboard.Engine.StreamingSearch

/-! Additional source and destination masks in Fast.go. These implications
    reduce exclusion to the actual BitSearch.Correct.choose move filter.
    A blank destination, including en passant, passes the Black mask. -/
namespace BitSearch.Fast
open BitSearch.Correct
set_option maxHeartbeats 450000

def bit (x : U) (s : Nat) := x.toBitVec.getLsbD s

/-- Each White square is tagged as a victim exactly when its occupant
    has no target. -/
def Tagged (r : Config) (b : Board) (vic : U) :=
  ∀ s, s < 64 → bit b.w s=true → (bit vic s=true ↔ r.tar[b.who s]! = 64)

/-- No non-White identity occupies a White square. -/
def IndexedWhite (b : Board) := ∀ s, s < 64 → bit b.w s=true → b.who s < 16

variable {opt : Run} {x : Frame} {vic dst : U} {m : Move} {ex : Nat} {α : Type}

private theorem rejected_white (zero : x.c=0) (noCastle : x.pending=false)
    (missing : opt.r.tar[m.id]! = 64) (skip : α) (accept : Frame → α) :
    choose opt x ex 0 m skip accept=skip := by
  cases x
  simp only at zero noCastle
  simp only [choose,Id.run,Id.bind_eq,Id.pure_eq,zero,noCastle,missing,beq_self_eq_true,
    Bool.not_false,Bool.true_or, Bool.false_and,Bool.false_eq_true,if_false,if_true,ite_self]

private theorem rejected_black (one : x.c=1) (captured : m.cap<32)
    (retained : opt.r.tar[m.cap]! ≠ 64) (skip : α) (accept : Frame → α) (sp : Nat) :
    choose opt x ex sp m skip accept=skip := by
  cases x
  simp only at one
  simp only [choose,Id.run,Id.bind_eq,Id.pure_eq,one,bne_iff_ne,Bool.and_eq_true,
    decide_eq_true_eq,captured,retained, true_and, if_true, show (1==0)=false by decide,
    Bool.false_eq_true, if_false]
  rw [if_pos retained]

theorem white_prefilter (zero : x.c=0) (noCastle : x.pending=false)
    (tags : Tagged opt.r x.b vic) (loc : x.b.pos m.id < 64)
    (src : bit x.b.w (x.b.pos m.id)=true) (index : x.b.who (x.b.pos m.id)=m.id)
    (drop : bit (~~~vic) (x.b.pos m.id)=false) (skip : α) (accept : Frame → α) :
    choose opt x ex 0 m skip accept=skip := by
  have victim : bit vic (x.b.pos m.id) = true := by
    simpa [bit,BitVec.finite_getLsbD_not,-BitVec.getElem_not,BitVec.finite_getElem_not,loc] using drop
  have missing := (tags _ loc src).mp victim
  rw [index] at missing
  exact rejected_white zero noCastle missing skip accept

theorem black_prefilter (one : x.c=1) (tags : Tagged opt.r x.b vic)
    (ok : IndexedWhite x.b) (onBoard : m.dst < 64)
    (capture : bit x.b.w m.dst=true → x.b.who m.dst=m.cap)
    (allowed : bit dst m.dst=true)
    (drop : bit (dst &&& (~~~x.b.w ||| vic)) m.dst=false)
    (skip : α) (accept : Frame → α) (sp : Nat) :
    choose opt x ex sp m skip accept=skip := by
  have blocked : bit x.b.w m.dst=true ∧ bit vic m.dst=false := by
    unfold bit at *
    simpa [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.finite_getLsbD_not,-BitVec.getElem_not,BitVec.finite_getElem_not,onBoard,allowed] using drop
  have cap := capture blocked.1
  have paid : opt.r.tar[m.cap]! ≠ 64 := by
    intro e
    rw [←cap] at e
    have contra := (tags _ onBoard blocked.1).mpr e
    rw [blocked.2] at contra
    contradiction
  have lt := ok _ onBoard blocked.1
  exact rejected_black one (by omega) paid skip accept sp

#print axioms white_prefilter
#print axioms black_prefilter
end BitSearch.Fast
