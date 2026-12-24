import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Travel.RouteDefs
import Stalemate.Bounds.Opening.Tight

/-! The destination restriction leaves no White pawn capable of
    promoting, even if the opponent is allowed arbitrary replies. -/
namespace Chess.Route
open Kind

def PawnSquare (s : Sq) := s.2=1 ∨ s=(4,2) ∨ s=(7,3)

def PawnSites (p : Pos) := ∀ s, p.board s=some (white,pawn) → PawnSquare s

theorem pawnSites_start : PawnSites start := by
  intro s home
  left
  simp only [start] at home
  split at home
  · contradiction
  split at home <;> first | assumption | contradiction | skip
  all_goals
    simp [baseKind,white,black] at home
    repeat first | split at home | contradiction

private theorem advance {p : Pos} {m : Move} (prior : PawnSites p)
    (side : p.turn=white) (ok : allowed p pawn m=true) :
    m.dst.2 ≤ 4 ∧ (m.dst.2=4 → 6 ≤ m.dst.1) := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
  have src := ok.1.1.1.1.2
  rw [side] at src
  have old := prior _ src
  simp only [PawnSquare,Prod.mk.injEq,Prod.ext_iff] at old
  have ps := ok.1.2
  simp only [pseudo,if_true,pawnOK,side,white,nextRank,if_true,front,one] at ps
  split at ps <;> simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps <;> arith

theorem pawn_no_promotion {p : Pos} {m : Move} {k : Kind} (prior : PawnSites p)
    (side : p.turn=white) (ok : allowed p k m=true) : promotes p.turn k m.dst=false := by
  by_cases h : k=pawn
  · subst k
    have low := (advance prior side ok).1
    simp [promotes,side,white,back]
    arith
  · simp [promotes,h]

theorem pawnSites_step {p : Pos} {m : Move} {k : Kind} (prior : PawnSites p)
    (res : restricted p m) (ok : allowed p k m=true) : PawnSites (after p k m) := by
  intro s occ
  rcases new_piece occ with old|⟨turn,dst,kind⟩|⟨_,_,bad⟩
  · exact prior _ old
  · have same := pawn_no_promotion prior turn.symm ok
    simp [same] at kind
    subst k s
    obtain ⟨bound,file⟩ := advance prior turn.symm ok
    have legal := res turn.symm
    change m.dst ∈ [(4,2),(0,4),(2,6),(7,3),(3,6),(1,6),(1,7),(2,7),(4,5)] at legal
    simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
    rcases legal with e|e|e|e|e|e|e|e|e <;> simp [e,PawnSquare] at *
  · contradiction

#print axioms pawnSites_start
#print axioms pawn_no_promotion
#print axioms pawnSites_step
end Chess.Route
