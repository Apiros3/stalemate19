import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Attacks.StrikeTable
import Stalemate.Bitboard.Attacks.StrikeScan
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast Flags
open Site.Table Look
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
variable {a t u : Sq}

theorem point (ha : a∈squares) : file (index a)=a.1 ∧ rank (index a)=a.2 := by
  have bound := (mem_squares a).mp ha
  unfold file rank index
  constructor <;> arith

theorem delta (ha : a∈squares) (ht : t∈squares) :
    xdist (index a) (index t)=((a.1:Int)-t.1).natAbs ∧
    ydist (index a) (index t)=((a.2:Int)-t.2).natAbs := by
  rw [xdist,ydist,(point ha).1,(point ha).2,(point ht).1,(point ht).2];exact ⟨rfl,rfl⟩

theorem distinct (ha : a∈squares) (ht : t∈squares) :
    decide (index a≠index t)=decide (a≠t) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun ne e => ne (congrArg index e),fun ne e => ne (square_index_unique ha ht e)⟩

theorem soldierEq (ha : a∈squares) (ht : t∈squares) (d : Side) :
    bit geometry.go[(5+col d)*64+index a]! (index t) =
      (decide (a.1=t.1) && (nextRank d a.2 t.2 || (decide (a.2=home d) && nextRank d (front d) t.2))) := by
  rw [moves (by have p := side d;arith) (square_index_bound ha) (square_index_bound ht),offer,distinct ha ht]
  apply Bool.eq_iff_iff.mpr
  cases d <;>
    simp [col,legal,push,Site.Table.walk,Site.Table.two,(delta ha ht).1,(point ha).2,(point ht).2,
      nextRank,front,home,Prod.ext_iff] <;> arith

theorem hitEq (ha : a∈squares) (ht : t∈squares) (d : Side) :
    bit geometry.take[col d*64+index a]! (index t) =
      (nextRank d a.2 t.2 && Chess.one a.1 t.1) := by
  rw [takes (by have p := side d;arith) (square_index_bound ha) (square_index_bound ht),offer,distinct ha ht]
  apply Bool.eq_iff_iff.mpr
  cases d <;>
    simp [col,legal,Site.Table.hit,Site.Table.walk,(delta ha ht).1,(point ha).2,(point ht).2,
      nextRank,Chess.one,Prod.ext_iff] <;> arith

private theorem mulTwo (x y : Nat) :
    x*y=2 ↔ (x=1 ∧ y=2) ∨ (x=2 ∧ y=1) := by
  constructor
  · intro h
    have pos : 0<y := by cases y <;> simp_all
    have le : x≤x*y := by simpa using Nat.mul_le_mul_left x pos
    rcases (show x=0 ∨ x=1 ∨ x=2 by arith) with rfl|rfl|rfl <;> simp_all <;> arith
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rfl

def patternAt (a t : Sq) (k : Kind) : Bool :=
  match k with
  | .rook => Chess.orth a t
  | .knight => (Chess.one a.1 t.1 && Chess.two a.2 t.2) ||
               (Chess.two a.1 t.1 && Chess.one a.2 t.2)
  | .bishop => Chess.diag a t
  | .queen => Chess.orth a t || Chess.diag a t
  | .king => Chess.near a.1 t.1 && Chess.near a.2 t.2
  | .pawn => false

theorem shape (ha : a∈squares) (ht : t∈squares) (k : Kind) (ne : k≠.pawn) :
    bit geometry.go[pieceIndex k*64+index a]! (index t) =
       (decide (a≠t) && patternAt a t k) := by
  have lt : pieceIndex k<5 := by cases k <;> first | contradiction | decide
  rw [moves (by arith) (square_index_bound ha) (square_index_bound ht),offer,distinct ha ht,legal,if_pos lt]
  apply Bool.eq_iff_iff.mpr
  cases k <;> try contradiction
  all_goals
    simp [manTest,pieceIndex,(delta ha ht).1,(delta ha ht).2,patternAt,Chess.diag,Chess.orth,
      Chess.one,Chess.two,Chess.near,Prod.ext_iff,Nat.mul_eq_zero,mulTwo] <;> arith

theorem straightEq (ha : a∈squares) (ht : t∈squares) :
    aligned (index a) (index t)=(Chess.orth a t || Chess.diag a t) := by
  apply Bool.eq_iff_iff.mpr
  simp [aligned,(delta ha ht).1,(delta ha ht).2,Chess.diag,Chess.orth,Nat.mul_eq_zero]
  arith

#print axioms hitEq
#print axioms soldierEq
#print axioms shape
end BitSearch.Correct.Physical
