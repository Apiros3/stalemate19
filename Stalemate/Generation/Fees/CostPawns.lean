import Stalemate.Generation.Capture.SeedSparse
import Stalemate.Bitboard.Refinement.WordWalk

/-! Sparse lists from the common pawn screen, represented by three masks.
    Off-board points are ignored when encoding but not removed from
    the geometric tests used to compute the sparse lists. -/
namespace Chess.Generator.Scan.Rapid
open Chess.Cpp BitSearch BitSearch.Fast

structure Pawns where
  taken : U
  caps : U
  own : U

def boardMask : List Sq → U
  | [] => 0
  | t::xs => if inside t then sq (index t) ||| boardMask xs else boardMask xs

@[noinline] def encodePawns (k : Sq) (slots : List Int) : Pawns :=
  let ps := Pawnset.taken slots
  let mobile := Gate.loose k ps
  let caps := Gate.fronts k ps mobile
  ⟨boardMask ps,boardMask caps,boardMask (Gate.liable mobile caps)⟩

theorem boardMask_eq (ts : List Sq) {s : Sq} (hs : s∈squares) :
    bit (boardMask ts) (index s)=true ↔ s∈ts := by
  induction ts with
  | nil => simp [boardMask,bit_z]
  | cons t ts ih =>
    rw [boardMask,List.mem_cons]
    split
    · next on =>
      have small := of_decide_eq_true on
      have bound := (mem_squares s).mp hs
      have lt : index t<64 := by unfold index; omega
      have same : index t = index s ↔ s=t := by
        constructor
        · intro e
          unfold index at e
          apply Prod.ext <;> omega
        · intro e;rw [e]
      rw [bit_or,Bool.or_eq_true,bit_sq lt,decide_eq_true_eq,same,ih]
    · next off =>
      have diff : s≠t := by
        intro e
        subst t
        exact off (decide_eq_true ((mem_squares s).mp hs))
      simp only [ih,diff,false_or]

theorem taken_eq (b : Seed) {s : Sq} (hs : s∈squares) :
    bit (encodePawns b.k b.slots).taken (index s)=true ↔ b.p s :=
  boardMask_eq _ hs

theorem caps_eq (b : Seed) {s : Sq} (hs : s∈squares) :
    bit (encodePawns b.k b.slots).caps (index s)=true ↔ b.caps s :=
  (boardMask_eq _ hs).trans (Gate.front_eq b s)

theorem own_eq (b : Seed) {s : Sq} (hs : s∈squares) :
    bit (encodePawns b.k b.slots).own (index s)=true ↔ b.own s :=
  (boardMask_eq _ hs).trans (Gate.own_eq b s)

#print axioms taken_eq
#print axioms caps_eq
#print axioms own_eq
end Chess.Generator.Scan.Rapid
