import Stalemate.Constructive.Range
import Stalemate.Bitboard.Simulation.ProbeLaunch
namespace BitSearch.Correct.Physical
open BitSearch.Fast Chess.Groups
set_option maxHeartbeats 160000
set_option maxRecDepth 9000
theorem finish_collect (b : Board) (g : Geo) (c : Nat) (src dst : U) (out : Array Move) :
    appendCastles b g c src dst out =
      if castleGate b c src then
        emitCastle b g c (occupancy b c) dst 1 (emitCastle b g c (occupancy b c) dst 0 out)
      else out := by
  simp only [appendCastles,Id.bind_eq,Id.pure_eq,Id.run,Std.Range.finite_forIn_eq_forIn_range',
    show List.range' 0 ([:2] : Std.Range).size 1=[0,1] from rfl,List.forIn_cons,List.forIn_nil]
  have lift (test : Prop) [Decidable test] (a b : Array Move) :
      (if test then ForInStep.yield a else ForInStep.yield b) = ForInStep.yield (if test then a else b) :=
    (apply_ite ForInStep.yield test a b).symm
  simp only [lift]
  rfl

#print axioms finish_collect
end BitSearch.Correct.Physical
