import Stalemate.Bitboard.Simulation.ProbeMoves
import Stalemate.Bitboard.Moves.ProbePassage
import Stalemate.Bitboard.Loader.ProbeLoader
import Stalemate.Bitboard.Moves.ProbeUpdate
/-! Local agreement, assembled from the loaded price, index, move, and
    flag proofs. A checked table describes one configuration only and
    contains no result from any search. -/
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Generator.Scan BitSearch.Fast
set_option maxHeartbeats 1100000
set_option maxRecDepth 60000
variable {cfg : Config} {r : Chess.Cpp.Config}

theorem accepts (geo : cfg.g=BitSearch.geometry) (rates : Rates cfg r.tg)
    (head : Header cfg r) (weights : Weights cfg r) (post : SafeKing cfg r) :
    Accepted cfg r := by
  intro x n v m t path h pre same ex sp
  exact attempt_iff path h geo rates head weights pre same ex sp (post _ _ _ _ _ path h pre same)

theorem round_actual (geo : cfg.g=BitSearch.geometry) (head : Header cfg r) (load : Loaded cfg r)
    (rates : Rates cfg r.tg) (row : RowMask cfg) (grid : Load.boardPrices cfg.g=true)
    (weights : Weights cfg r) (home : pop cfg.home=r.homeSq.length) (post : SafeKing cfg r) :
    Round cfg r := by
  have before : CheckKing cfg r := fun _ _ _ path h => Aligned.checkEq path h geo
  exact round_ok head rates home (mate (moves geo) before post)
    (numbers geo head load rates row grid)
    (pairs geo head load rates row grid (moves geo) (accepts geo rates head weights post))

theorem concrete {n : Nat} (checked : checkAll n checkedRowTables=true)
    (grid : Load.boardPrices BitSearch.geometry=true)
    (post : ∀ {cfg : Config} {r : Chess.Cpp.Config}, cfg.g=BitSearch.geometry → SafeKing cfg r) :
    RowWise n := by
  rw [checkAll_eq] at checked
  intro x mem y variant _ prices head _
  have geo : (load y).g=BitSearch.geometry := (parts _ _ _).2.2.2
  have table := variants_loaded (List.all_eq_true.mp checked x mem) variant
  exact ⟨matchedChanges prices (load_weights y),
    round_actual geo head table prices (rowMask_setup _ _) (by rw [geo];exact grid)
      (load_weights y) (home_length y) (post geo)⟩

theorem complete_of_king
    (post : ∀ {cfg : Config} {r : Chess.Cpp.Config}, cfg.g=BitSearch.geometry → SafeKing cfg r)
    (tables : Joint.checkTogether checkedRowTables checkedRowTables=true)
    (ok : accelerated=true) :
    LeastStalemate 19 := by
  rw [Joint.joint_eq] at tables
  obtain ⟨odd,even⟩ := Bool.and_eq_true_iff.mp tables
  have value : (Load.boardPrices BitSearch.geometry &&
      Joint.checkTogether (checkedRow 17) (checkedRow 18))=true := ok
  have grid := (Bool.and_eq_true_iff.mp value).1
  exact row_minimum (concrete odd grid post) (concrete even grid post) ok

#print axioms complete_of_king
end BitSearch.Correct.Physical
