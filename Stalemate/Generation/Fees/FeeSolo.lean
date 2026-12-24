import Stalemate.Generation.Fees.FeeTotal
namespace Chess.Generator.Scan.Rapid
open Chess.Kind Chess.Ledger Chess.Endpoint Chess.Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp
open Chess.Cpp.Victim
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

@[noinline] def soloFee (x : Run) (cs : Option Bool) : List Nat :=
  (Chess.Cpp.alternatives (feeKey x)).flatMap (Origin.price cs x.s.w)

theorem soloFee_eq (x : Run) (n : Nat) (cs : Option Bool) (sub : List Sq)
    (db : DecidablePred (block x.s sub)) (dr : DecidablePred (requested x.s sub)) :
    fastFee x n cs sub db dr = soloFee x cs := by
  rw [soloFee,Origin.price_eq]
  exact feePrefix x cs n sub db dr

#print axioms soloFee_eq
end Chess.Generator.Scan.Rapid
