import GeoRule
import ScanBridge
/-! Discharge the geometry and board invariant hypotheses from the
    optimized search interface. The remaining simulation statements
    concern the separate indexed chess model. -/
namespace Chess.Generator.Scan
open BitSearch.Fast BitSearch.Correct Chess.Cpp

theorem actualLaws {n : Nat} {x : Raw}
    (sim : Covers load Propose.pot slot (Chess.Cpp.alternatives x) n) :
    BoardLaws n x := fields_from_geometry Site.actualRule sim

theorem actualRow {n : Nat} {x : Raw} (size : n=17 ∨ n=18)
    (sim : Covers load Propose.pot slot (Chess.Cpp.alternatives x) n) :
    fastVerify n x = verify n x := fast_eq size (actualLaws sim)

theorem minimum_after_layout (odd : Simulates 17) (even : Simulates 18) (ok : accelerated=true) :
    LeastStalemate 19 := accelerated_minimum Site.actualRule odd even ok

#print axioms actualRow
#print axioms minimum_after_layout
end Chess.Generator.Scan
