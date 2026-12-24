import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Traversal.BitNeed
import Stalemate.Search.Reference.SearchPromotion

/-! Correspondence between board slots, lane masks and mathematical squares. -/
namespace BitSearch.Correct
open Chess Chess.Ledger Chess.Cpp Chess.Kind
set_option maxHeartbeats 900000

theorem square_lt {s : Sq} (h : s ∈ squares) : index s < 64 := by
  have := (mem_squares _).mp h
  unfold index
  arith

theorem decode_index {s : Sq} (h : s ∈ squares) : decodeSq (index s) = s := by
  have hh := (mem_squares _).mp h
  unfold decodeSq index
  apply Prod.ext <;> dsimp <;> arith

theorem index_eq {s t : Sq} (hs : s ∈ squares) (ht : t ∈ squares) :
    index s=index t ↔ s=t := by
  constructor
  · intro e
    rw [←decode_index hs,e,decode_index ht]
  · exact congrArg index

theorem origin_mem {i : Sq} (h : i ∈ origins) : i ∈ squares := by
  have := code_bounds h
  apply (mem_squares _).mpr
  arith

theorem slots : (List.range 16) = origins.map index := by decide +kernel

theorem piece_eq {k j : Kind} : pieceIndex k = pieceIndex j ↔ k=j := by
  cases k <;> cases j <;> decide

theorem pawn_eq {k : Kind} : pieceIndex k = 5 ↔ k = pawn := @piece_eq k pawn

def mode (cm : Nat) (p : Option Bool) :=
  ∀ sh, p = some sh → (cm == 1) = sh

theorem joint_eq {cm : Nat} {p : Option Bool} {o : Sq} (h : mode cm p) (ho : o ∈ origins) :
    joint cm (index o) p.isSome = involved p o := by
  cases p with
  | none => rfl
  | some sh =>
    have eq := h sh rfl
    have king : index o=4 ↔ o=(4,0) := index_eq (t:=(4,0)) (origin_mem ho) (by decide)
    have left : index o=0 ↔ o=(0,0) := index_eq (t:=(0,0)) (origin_mem ho) (by decide)
    have right : index o=7 ↔ o=(7,0) := index_eq (t:=(7,0)) (origin_mem ho) (by decide)
    apply Bool.eq_iff_iff.mpr
    cases sh <;> simp [joint,involved,eq,corner,back,white,king,left,right]

theorem corridor_eq {cm : Nat} {sh : Bool} {s : Sq} (e : (cm == 1)=sh)
    (hs : s ∈ squares) : corridor cm (index s) = lane (some sh) s := by
  have check : ∀ h : Bool, ∀ t ∈ squares, corridor (if h then 1 else 2) (index t) = lane (some h) t := by
    decide +kernel
  have facts := check sh s hs
  cases sh <;> simp only [corridor,e,if_true,Bool.false_eq_true,if_false] <;> exact facts

theorem from_eq {cm : Nat} {p : Option Bool} {o : Sq} (h : mode cm p) (ho : o ∈ origins)
    (s : Sq) : fromSquare cm (index o) p.isSome (index s) = index (location p o s) := by
  rw [fromSquare,joint_eq h ho,location]
  split
  · rename_i yes
    cases p with
    | none => contradiction
    | some sh =>
      have e := h sh rfl
      simp only [involved,decide_eq_true_eq] at yes
      rcases yes with rfl|rfl <;> cases sh <;> simp [refSquare,corner,transit,back,index,white,e]
  · rfl

theorem loc_mem {p : Option Bool} {o s : Sq} (hs : s ∈ squares) : location p o s ∈ squares := by
  unfold location
  split
  · rename_i involved'
    cases p with
    | none => contradiction
    | some sh =>
      simp only [involved,decide_eq_true_eq] at involved'
      rcases involved' with rfl|rfl <;> cases sh <;> decide
  · exact hs
end BitSearch.Correct
