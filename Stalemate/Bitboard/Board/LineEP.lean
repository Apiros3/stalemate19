import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Board.LineIssue
namespace BitSearch.Fast.Site
set_option maxHeartbeats 700000
variable {b : Board} {g : Geo} {c s : Nat} {m : Move}

theorem Safe.after (h : Safe b m c) (v : Whole b c) (pay : Nat) :
    (b.make m pay).ep=Paint.afterEP b m :=
  congrArg Prod.fst (Paint.bits h v.toMarked pay 0)

theorem Safe.empty (h : Safe b m c) (pay : Nat) (ordinary : m.castle=32)
    (hs : s<64) (outside : m.dst≠s) (empty : b.who s=32) :
    (b.make m pay).who s=32 := by
  rw [h.who pay hs]
  simp [last,ordinary,next,Line.shift,Line.remove,Line.put,outside]
  intro _; unfold hit; split <;> simp [Line.remove,line,empty]

theorem Safe.arrival (h : Safe b m c) (pay : Nat) (ordinary : m.castle=32) :
    (b.make m pay).who m.dst=m.id := by
  rw [h.who pay h.dest]
  simp [last,ordinary,next,Line.shift,Line.put]

theorem Safe.epEvidence (h : Safe b m c) (v : Whole b c) (pay : Nat) (ordinary : m.castle=32)
    (pawn : b.kind m.id=5) (middle : (b.make m pay).ep<64)
    (vacant : b.who (b.make m pay).ep=32)
    (apart : m.dst≠(b.make m pay).ep) (link : (b.make m pay).ep ^^^ 8=m.dst) :
    let z := b.make m pay
    z.who z.ep=32 ∧ bit (z.ours (1-c)) (z.ep ^^^ 8)=false ∧ roy (z.who (z.ep ^^^ 8))=false := by
  dsimp only
  have no : roy m.id=false := Bool.eq_false_iff.mpr (by
    intro yes
    have king := (v.king _ h.mover).mpr yes
    arith)
  rw [link,h.arrival pay ordinary]
  refine ⟨h.empty pay ordinary middle apart vacant,?_,no⟩
  have updated := h.marked v.toMarked pay
  have moving := h.mover
  have col := h.color
  rcases h.side with a|a <;>
    simp [a,Board.ours,updated.white _ h.dest,updated.black _ h.dest,h.arrival pay ordinary,
      light,dark] <;> arith

theorem Whole.newEP (v : Whole b c) (hc : c=0 ∨ c=1) (geo : grid g=true)
    (issue : Issued g b c m) (pay : Nat) :
    let z := b.make m pay
    z.ep<64 → z.who z.ep=32 ∧ bit (z.ours (1-c)) (z.ep ^^^ 8)=false ∧
      roy (z.who (z.ep ^^^ 8))=false := by
  have law := v.safe hc geo issue
  dsimp only
  intro mid
  have rule := law.after v pay
  simp only [Paint.afterEP,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at rule
  split at rule
  · next event =>
    obtain ⟨pawn,step⟩ := event
    cases issue with
    | normal a t p ha ht own _ _ cand clear _ =>
      apply law.epEvidence v pay rfl pawn mid
      all_goals
        have src := (v.owner hc ha own).2.2
        simp only [src] at rule step pawn
        obtain ⟨point,on⟩ := ep_grid geo hc ha ht pawn cand step
      · rw [rule]
        have path : openLine b g c a t := by
          simp only [bne_iff_ne] at clear
          unfold openLine;exact Decidable.byContradiction clear
        exact v.clear hc path (by arith) on
      · rw [rule];dsimp only;arith
      · rw [rule];exact point
    | fortify j _ _ _ =>
      change b.kind (kingId c)=5 at pawn
      rw [v.kingKind hc] at pawn
      contradiction
  · arith

#print axioms Whole.newEP
end BitSearch.Fast.Site
