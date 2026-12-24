import Stalemate.Bitboard.Simulation.ProbeSteps
namespace BitSearch.Correct.Physical
open BitSearch.Fast Chess.Groups
set_option maxHeartbeats 100000
set_option maxRecDepth 4500
theorem launched (b : Board) (g : Geo) (c : Nat) (dst : U) (a : Nat) (out : Array Move) :
    (launch b g c dst a out).toList =
      out.toList ++ bits.flatMap fun t => atTarget b g c dst a (Chess.Cpp.index t) := by
  have le := walk_flat (emitTarget b g (occupancy b c) (b.who a) (b.kind (b.who a)) a)
    (shots b g c dst a) out (fun t => if unobstructed b g c a t then prints b a t else [])
    (emitted b g c a)
  have andIte (p q : Bool) (xs : List Move) : (if p && q then xs else []) = if p then (if q then xs else []) else [] := by cases p <;> cases q <;> rfl
  simp only [atTarget,andIte]
  exact le

#print axioms launched
end BitSearch.Correct.Physical
