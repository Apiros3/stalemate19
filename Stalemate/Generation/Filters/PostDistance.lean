import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Search.Reference.SearchCost
/-! Empty-board distances for the three later filters. A Black officer's
    distance is looked up from the destination back to the starting point,
    because its graph is undirected. -/
namespace Chess.Post.Tables
open Ledger Kind Cpp

variable {p : Pos} {k : Kind} {m : Move} {o s t : Sq}

theorem reverse_step (ok : allowed p k m=true) (np : k≠pawn)
    (normal : isCastle k m≠true) : OfficerStep k m.dst m.src := by
  obtain ⟨src,dst,_,ne⟩ := moveData ok
  refine ⟨dst,src,np,?_⟩
  simp only [allowed,Bool.and_eq_true] at ok
  have attack := ok.1.2
  simp only [pseudo,if_neg np,if_neg normal] at attack
  have ray : clear (fun _ => none) m.dst m.src = true :=
    (clear_iff ..).mpr (fun _ _ _ => rfl)
  cases k <;> first | contradiction |
    simp only [attacks,Bool.and_eq_true,Bool.or_eq_true,ray,one,two,orth,diag,
      near,decide_eq_true_eq,ne.symm,ne,not_false_eq_true,true_and,and_true] at attack ⊢ <;> refine ⟨ne.symm,?_⟩ <;> arith

/-- Rooks may use the transit square. The king pays one for its castle. -/
def ride (z : Kind) (a x : Sq) :=
  if z=rook then
    if a.1=0 then min (distance rook x (0,7)) (distance rook x (3,7))
    else min (distance rook x (7,7)) (distance rook x (5,7))
  else if z=king then
    min (distance king x (4,7))
      (1 + min (distance king x (2,7)) (distance king x (6,7)))
  else distance z x (mirrorSq a)

theorem ride_step (step : OfficerStep k t s) (ha : o ∈ squares) :
    ride k o t ≤ ride k o s + 1 := by
  by_cases r : k=rook
  · subst k
    have a := officer_triangle (u:=(0,7)) step (by decide)
    have b := officer_triangle (u:=(3,7)) step (by decide)
    have c := officer_triangle (u:=(7,7)) step (by decide)
    have d := officer_triangle (u:=(5,7)) step (by decide)
    simp only [ride,if_true]; split <;> arith
  by_cases e : k=king
  · subst k
    have a := officer_triangle (u:=(4,7)) step (by decide)
    have b := officer_triangle (u:=(2,7)) step (by decide)
    have c := officer_triangle (u:=(6,7)) step (by decide)
    simp only [ride,if_neg r,if_true]; arith
  simp only [ride,if_neg e,if_neg r]
  exact officer_triangle step ((mirror_mem _).mpr ha)

/-- Pawn distance from the original black pawn at file x. -/
def pawnD (x : Nat) (s : Sq) :=
  let vertical := 6-s.2
  let horizontal := deltaCoord x s.1
  if 6<s.2 ∨ vertical < horizontal then 50
  else if horizontal+2 ≤ vertical then vertical-1 else vertical

theorem pushes (ok : allowed p pawn m=true) (side : p.turn=black) :
    (m.src.2=m.dst.2+1 ∧ deltaCoord m.src.1 m.dst.1 ≤ 1) ∨
    (m.src.2=6 ∧ m.dst.2=4 ∧ m.src.1=m.dst.1) := by
  simp only [allowed,Bool.and_eq_true] at ok
  have move : pawnOK p m=true := ok.1.2
  simp only [pawnOK,side,nextRank,Chess.home,front,black,Bool.false_eq_true,if_false,one] at move
  unfold deltaCoord
  split at move <;> simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at move <;> arith

set_option maxHeartbeats 1400000 in
theorem pawn_step (ok : allowed p pawn m=true) (side : p.turn=black) (x : Nat) :
    pawnD x m.dst ≤ pawnD x m.src + 1 := by
  have h := pushes ok side
  simp only [pawnD,deltaCoord] at h ⊢
  split <;> split <;> repeat first | arith | split

theorem origin_on {z : Kind} {l : Label} (h : Journey 5 s (black,z) l) :
    l.origin ∈ squares := by
  obtain ⟨a,old⟩ := origin_exists h
  rcases l with ⟨⟨i,j⟩,w,g⟩
  rw [mem_squares]
  simp only [start] at old
  split at old
  · contradiction
  · split at old <;> simp_all [black,white]

theorem pawn_origin {u : Man} {l : Label}
    (h : Journey 5 s u l) (eq : u=(black,pawn)) : l.origin.2=6 := by
  induction h with
  | @initial s u hit =>
    subst u
    change s.2=6
    cases s
    simp only [start] at hit
    split at hit
    · contradiction
    · split at hit
      all_goals simp_all [white,black,baseKind] <;> repeat first | contradiction | split at hit | simp at hit
  | @moved p k m a _ ok ih =>
    simp only [Prod.mk.injEq] at eq
    split at eq
    · next yes =>
      simp only [allowed,Bool.and_eq_true,if_pos yes,decide_eq_true_eq] at ok
      exact (ok.1.1.2.1 eq.2).elim
    · exact ih (Prod.ext eq.1 eq.2)
  | joint => simp at eq

#print axioms ride_step
#print axioms pawn_step
end Chess.Post.Tables
