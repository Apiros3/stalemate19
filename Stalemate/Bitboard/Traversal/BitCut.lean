import Stalemate.Bitboard.Traversal.BitStart
namespace BitSearch.Correct
open Chess Chess.Ledger Chess.Cpp
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

variable {f w a d c : Nat} {run : BitSearch.Run} {b : BitSearch.Board}
  {pending : Bool} {dom slack : Int} {acc : BitSearch.Acc}

theorem go_negative (h : slack < 0) :
    go run f b c w a d pending dom slack acc = acc := by
  cases f <;> exact if_pos h

theorem go_time (h : 0 ≤ slack) (h' : run.cutoff ≠ 0 ∧ run.cutoff ≤ acc.count) :
    go run f b c w a d pending dom slack acc = {acc with status := 2} := by
  have jump : (run.cutoff != 0 && acc.count ≥ run.cutoff) = true := by simp [h'.1,h'.2]
  cases f <;> exact (if_neg (Int.not_lt.mpr h)).trans (if_pos jump)

theorem go_need (h : 0 ≤ slack) (h' : run.cutoff = 0 ∨ acc.count < run.cutoff)
    (bad : w < BitSearch.need run.r b pending ∨ dom < 0) :
    go run f b c w a d pending dom slack acc = {acc with count:=acc.count+1} := by
  have jump : (run.cutoff != 0 && acc.count ≥ run.cutoff) = false := by
    rcases h' with h'|h' <;> simp [h',show acc.count < run.cutoff → ¬acc.count ≥ run.cutoff from Nat.not_le.mpr]
  have stop : (w < BitSearch.need run.r b pending || dom < 0) = true := by simp [bad]
  cases f <;> exact (if_neg (Int.not_lt.mpr h)).trans ((if_neg (Bool.eq_false_iff.mp jump)).trans (if_pos stop))

#print axioms go_need
end BitSearch.Correct
