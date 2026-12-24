import Stalemate.Generation.Scan.ScanFast
import Stalemate.Bitboard.Refinement.GeometryRule
import Stalemate.Generation.Scan.ScanCombined
import Stalemate.Generation.Setup.ScanRates
/-! The optimized execution path. The reference theorem Scan.minimum is
    independent of all assumptions in this file. -/
namespace Chess.Generator.Scan
open Chess.Cpp Chess.Cpp.Victim Ledger BitSearch.Correct BitSearch.Fast
variable {P : BitSearch.Board → Nat → Prop} {n : Nat} {x : Raw}

theorem fields_from_geometry (g : GeometryRule BitSearch.geometry P)
    (sim : Covers load Propose.pot slot (Chess.Cpp.alternatives x) n) :
    BoardLaws n x := by
  intro y mem
  have geo : (load y).g=BitSearch.geometry := (parts _ _ _).2.2.2
  have stable := row_preserved g _ geo
  exact ⟨sim y mem,runs stable _ _,fun _ => runs stable _ _⟩

/-- Restrict to codes proved necessary for an actual candidate. This
    excludes malformed promoted pieces from the simulation obligation. -/
def checkedRow (n : Nat) (x : Raw) : Bool :=
  if targetCodes x then fastVerify n x else true

/-- Native code must evaluate the complete scan only on a deliberate call. -/
@[noinline] def runAccelerated (odd even : Nat) : Bool :=
  Load.boardPrices BitSearch.geometry &&
    Joint.checkTogether (checkedRow odd) (checkedRow even)
noncomputable abbrev accelerated := runAccelerated 17 18

def Simulates (n : Nat) :=
  ∀ x ∈ generatedRows n, ∀ y ∈ Chess.Cpp.alternatives x, targetCodes y=true →
    Rates (load y) (fromInput y (Propose.pot y)).tg →
    Header (load y) (fromInput y (Propose.pot y)) →
    Agreement (load y) (fromInput y (Propose.pot y)) slot n

theorem verified_fast (size : n=17 ∨ n=18)
    (g : GeometryRule BitSearch.geometry P) (sim : Simulates n)
    (grid : Load.boardPrices BitSearch.geometry=true)
    (ok : checkAll n (checkedRow n)=true) :
    CheckedFiles n ((generatedRows n).filter targetCodes) Propose.pot slot := by
  apply verified
  · intro q l cs st sub ms pl len lim ini ready
    exact List.mem_filter.mpr ⟨exhaustive size _ _ _ _ _ _ pl len lim ini ready,
      printed_codes ready.spec⟩
  rw [checkAll_eq] at ok
  apply List.all_eq_true.mpr
  intro x mem
  obtain ⟨found,code⟩ := List.mem_filter.mp mem
  have h := List.all_eq_true.mp ok x found
  rw [checkedRow,if_pos code] at h
  have reps : Covers load Propose.pot slot (Chess.Cpp.alternatives x) n := by
    intro y actual
    have v := variant_codes code actual
    exact sim x found y actual v (config_rates grid v _) (header _ _ _)
  rwa [←fast_eq size (fields_from_geometry g reps)]

theorem accelerated_minimum (g : GeometryRule BitSearch.geometry P)
    (odd : Simulates 17) (even : Simulates 18) (ok : accelerated=true) :
    LeastStalemate 19 := by
  rw [accelerated,runAccelerated,Joint.joint_eq] at ok
  obtain ⟨grid,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
  exact minimum_of_files (verified_fast (.inl rfl) g odd grid left)
    (verified_fast (.inr rfl) g even grid right)

#print axioms accelerated_minimum
end Chess.Generator.Scan
