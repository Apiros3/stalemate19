import Stalemate.Constructive.Array
import Stalemate.Bitboard.Moves.ProbeFields
/-! The signed bitboard potential table is the exact 384-entry slice
    of the certificate vector. The solver and loader agree at every
    square and for every piece kind, without a row hypothesis. -/
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Generator.Scan BitSearch.Fast
set_option maxHeartbeats 700000
set_option maxRecDepth 20000

theorem setup_slice (g : Geo) (xs : Array Int) :
    (BitSearch.setup g xs).values=xs.extract 28 412 ∧
    (BitSearch.setup g xs).home=(Load.head g xs).fst := by
  rw [Load.split_eq]
  generalize Load.head g xs=h
  obtain ⟨home,k,m,p,t⟩ := h
  unfold Load.merge; dsimp only
  unfold Load.finish
  simp only [Id.run]
  split <;> exact ⟨rfl,rfl⟩

theorem read_part (xs : Array Int) (length : xs.size=412) (i : Nat) (hi : i<384) :
    (xs.extract 28 412)[i]! = xs[28+i]! := by
  have short : i < (xs.extract 28 412).size := by
    rw [Array.size_extract,length]; omega
  have long : 28+i<xs.size := by omega
  rw [getElem!_pos (xs.extract 28 412) i short,Array.finite_getElem_extract,getElem!_pos xs _ long]

theorem config_weights (g : Geo) (x : Raw) (p : Potential) :
    Weights (config g x p) (fromInput x p) := by
  intro k s on
  have upper : index s < 64 := by
    have hs := (mem_squares _).mp on
    unfold index; omega
  have pk : pieceIndex k<6 := by cases k <;> decide
  have lt : 64 * pieceIndex k + index s < 384 := by omega
  change (config g x p).value (pieceIndex k) (index s) = (p.val k s : Int)
  rw [Config.value,config,(setup_slice _ _).1,Nat.mul_comm (pieceIndex k),
    read_part _ (Chess.Generator.Scan.size x p) _ lt]
  exact entry x p k s on

theorem load_weights (x : Raw) : Weights (load x) (fromInput x (Propose.pot x)) :=
  config_weights _ _ _

theorem load_prices (x : Raw) (shared : Load.boardPrices geometry=true)
    (good : targetCodes x=true) :
    Weights (load x) (fromInput x (Propose.pot x)) ∧
    Rates (load x) (fromInput x (Propose.pot x)).tg :=
  ⟨load_weights x,config_rates shared good _⟩

#print axioms load_weights
#print axioms load_prices
end BitSearch.Correct.Physical
