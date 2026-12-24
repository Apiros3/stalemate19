import Stalemate.Bitboard.Board.LineEP
import Stalemate.Bitboard.Board.LineRights
import Stalemate.Bitboard.Board.LinePaid
/-! A single test on shared geometry suffices for every reachable
    position in the original and optimized bitboard searches. -/
namespace BitSearch.Fast.Site
set_option maxHeartbeats 500000
variable {b : Board} {g : Geo} {c : Nat} {m : Move}

theorem Whole.update (v : Whole b c) (hc : c=0 ∨ c=1) (geo : grid g=true)
    (issue : Issued g b c m) (pay : Nat) : Whole (b.make m pay) (1-c) := by
  have h := v.safe hc geo issue
  exact ⟨h.marked v.toMarked pay,(Edit.make_size _ _ _).trans v.len,
    fun _ hc => h.kingLive v pay hc,v.newEP hc geo issue pay,
    fun _ _ d j => h.flags v pay d j⟩

theorem geometryRule (geo : grid g=true) : GeometryRule g Whole := by
  refine ⟨fun c _ => initial c,?_,?_⟩
  · intro b c side h r e keep
    exact h.layout side r (e.symm ▸ geo) keep
  · intro b c side h m issuer pay _
    exact ⟨h.update side geo issuer pay, fun _ hi =>
      (h.safe side geo issuer).whiteLive pay hi⟩

theorem equivalent (geo : grid g=true) (xs : Array Int) (n : Nat) (cache : Bool) (prior : Nat) :
    run (setup g xs) n cache prior=BitSearch.run (setup g xs) n cache prior := by
  apply setup_eq
  apply row_preserved (geometryRule geo)
  have eq := (Load.summary g xs (Load.head g xs)).2.2.2.2.1
  rwa [←Load.split_eq] at eq

#print axioms Whole.update
#print axioms geometryRule
#print axioms equivalent
end BitSearch.Fast.Site
