import Stalemate.Bitboard.Simulation.ProbeOrdinary
namespace BitSearch.Correct.Physical
open BitSearch.Fast Chess.Groups
set_option maxHeartbeats 650000
set_option maxRecDepth 20000

theorem assemble (b : Board) (g : Geo) (c : Nat) (src dst : U) :
    b.gen g c src dst = appendCastles b g c src dst
      (walk (launch b g c dst) 64 (b.ours c &&& src) #[]) := by
  rw [←collect_eq,finish_collect]
  simp only [collect,castleGate,occupancy,launch]
  <;> rfl

theorem generate_list (b : Board) (g : Geo) (c : Nat) (src dst : U) :
    (b.gen g c src dst).toList = regularMoves b g c src dst ++ castleMoves b g c src dst := by
  rw [assemble,appendCastles_list,ordinary_list]

#print axioms generate_list
end BitSearch.Correct.Physical
