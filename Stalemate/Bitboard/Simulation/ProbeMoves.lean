import Stalemate.Bitboard.Simulation.ProbeEmit
import Stalemate.Bitboard.Simulation.ProbeAim
import Stalemate.Bitboard.Loader.ProbeCastleEq
import Stalemate.Bitboard.Simulation.ProbeTerminal
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger Chess.Groups BitSearch.Fast
set_option maxHeartbeats 1100000
set_option maxRecDepth 43000

variable {cfg : Config} {x : Frame} {n : Node} {r : Chess.Cpp.Config}
  {v : Victim} {s t : Sq} {z k : Kind} {src dst : U}

theorem source_pair (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) (hs : s∈squares) (src dst : U) :
    Correct.Paired (Mirrors cfg.g x n)
      (atSource x.b cfg.g x.c src dst (index s)) (rowSource n src dst s) := by
  have own_eq : bit (x.b.ours x.c) (index s) = owns n.p n.p.turn s := by
    rw [show x.c=Flags.col n.p.turn from h.color,h.owners _ hs]
  rw [atSource,rowSource,bit_and,own_eq]
  cases own : owns n.p n.p.turn s with
  | false => exact .nil
  | true =>
    cases active : bit src (index s) with
    | true =>
      refine flatPair (l:=bits) ?_
      intro t ht
      exact target_pair path h geo hs (enum_on t ht) own active dst
    | false =>
      have empty : bits.flatMap (rowTarget n src dst s)=[] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro t ht
        rw [rowTarget_eq hs (enum_on t ht) own,logicalShot,active];rfl
      simp only [Bool.true_and,Bool.false_eq_true,if_false,if_true,empty]
      exact .nil

theorem regular_pairs (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) (src dst : U) :
    Correct.Paired (Mirrors cfg.g x n)
      (regularMoves x.b cfg.g x.c src dst) (subsetMoves n src dst false) := by
  rw [ordered_rows,regularMoves]
  exact flatPair (fun s hs => source_pair path h geo (enum_on s hs) src dst)

theorem moves (geo : cfg.g=BitSearch.geometry) : Moves cfg r := by
  intro x n v path h src dst
  rw [generate_list,proposals]
  exact appendPair (regular_pairs path h geo src dst) (castleMoves_eq path h geo src dst)

#print axioms moves
end BitSearch.Correct.Physical
