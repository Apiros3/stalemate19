import Stalemate.Bitboard.Simulation.ProbeFinish
namespace BitSearch.Correct.Physical
open BitSearch.Fast Chess.Groups
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

theorem from_empty (f : Nat → Array Move → Array Move) (x : U)
    (g : Nat → List Move) (e : ∀ i out, (f i out).toList=out.toList ++ g i) :
    (walk f 64 x #[]).toList = bits.flatMap fun i =>
      if bit x (Chess.Cpp.index i) then g (Chess.Cpp.index i) else [] :=
  (walk_flat f x #[] g e).trans (List.nil_append _)

theorem ordinary_list (b : Board) (g : Geo) (c : Nat) (src dst : U) :
    (walk (launch b g c dst) 64 (b.ours c &&& src) #[]).toList = regularMoves b g c src dst := by
  unfold regularMoves atSource
  exact from_empty (launch b g c dst) (b.ours c &&& src)
    (fun a => bits.flatMap fun t => atTarget b g c dst a (Chess.Cpp.index t)) (launched b g c dst)

#print axioms ordinary_list
end BitSearch.Correct.Physical
