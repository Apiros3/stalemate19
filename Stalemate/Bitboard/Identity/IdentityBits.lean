import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Identity.IdentityEP
namespace BitSearch.Correct.Physical.Flags
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

def col (d : Side) := if d then 0 else 1
def right (w : Nat) (d : Side) (s : Bool) := w &&& Site.ticket (col d) s.toNat != 0
def excludes (i : Nat) (d : Side) (s : Bool) :=
  decide (i≠kingId (col d) ∧ i≠rookId (col d) s.toNat)

theorem side (d : Side) : col d=0 ∨ col d=1 := by cases d <;> decide
theorem wing (s : Bool) : s.toNat=0 ∨ s.toNat=1 := by cases s <;> decide

theorem read (p : Pos) (d : Side) (s : Bool) : right (rightsDigit p) d s = p.rights d s := by
  cases d <;> cases s <;>
    simp only [rightsDigit,white,black] <;>
    cases p.rights true false <;> cases p.rights true true <;>
    cases p.rights false false <;> cases p.rights false true <;> rfl

private theorem injectivity :
    ∀ u ∈ List.range 16, ∀ w ∈ List.range 16,
    right u true true=right w true true → right u true false=right w true false →
    right u false true=right w false true → right u false false=right w false false → u=w := by
  decide +kernel

theorem eq_of_rights {u w : Nat} (hu : u<16) (hw : w<16)
    (e : ∀ d s, right u d s=right w d s) : u=w :=
  injectivity _ (List.mem_range.mpr hu) _ (List.mem_range.mpr hw)
    (e _ _) (e _ _) (e _ _) (e _ _)

private theorem removeEach :
    ∀ u ∈ List.range 16, ∀ i ∈ List.range 32, ∀ d ∈ [true,false], ∀ s ∈ [true,false],
    right (remRights u i) d s = (right u d s && excludes i d s) := by
  decide +kernel

theorem remove {u : Nat} (hu : u<16) (i : Nat) (d : Side) (s : Bool) :
    right (remRights u i) d s = (right u d s && excludes i d s) := by
  by_cases bound : i<32
  · exact removeEach _ (List.mem_range.mpr hu) _ (List.mem_range.mpr bound)
      _ (by cases d <;> simp) _ (by cases s <;> simp)
  · have small := Site.castle_bounds (side d) (wing s)
    have off : excludes i d s=true := by
      unfold excludes;apply decide_eq_true;arith
    rw [off,Bool.and_true]
    congr 1
    unfold remRights
    split <;> first | rfl | arith

theorem bound {w : Nat} (lt : w<16) (i : Nat) : remRights w i<16 := by
  unfold remRights
  split <;> first | exact lt | exact Nat.lt_of_le_of_lt Nat.and_le_left lt

theorem cornerData (d : Side) (s : Bool) : corner d s∈ids ∧ corner d s∈squares ∧
    Memo.number (corner d s) = rookId (col d) s.toNat ∧
    index (corner d s)=Site.homeR (col d) s.toNat := by
  cases d <;> cases s <;> decide +kernel

#print axioms remove
#print axioms eq_of_rights
end BitSearch.Correct.Physical.Flags
