import Stalemate.Bitboard.Simulation.ProbeReach
import Stalemate.Generation.Scan.ScanBridge
namespace Chess.Generator.Scan
open Chess.Cpp Chess.Cpp.Victim Ledger BitSearch.Correct BitSearch.Fast
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
variable {n : Nat} {cfg : BitSearch.Config} {r : Chess.Cpp.Config}

/-- Only a row which keeps the king can be used in the proof. This
    criterion is invariant under the queen variant. -/
def retainedKing (x : Raw) :=
  ((fromInput x (Propose.pot x)).tg (4,0)).isSome

theorem variant_king {x y : Raw} (mem : y∈Chess.Cpp.alternatives x) :
    retainedKing y = retainedKing x := by
  unfold Chess.Cpp.alternatives at mem
  split at mem
  · obtain rfl := List.mem_singleton.mp mem
    rfl
  · next j eq =>
    rcases List.mem_cons.mp mem with same|rest
    · rw [same]
    obtain rfl := List.mem_singleton.mp rest
    have data := List.mem_of_find?_eq_some eq
    obtain ⟨u,_,id⟩ := List.mem_map.mp data
    have ne : j ≠ (4:Nat) := by omega
    change (decodeTarget (4,0) ((x.set! j _)[4]?.getD (-1))).isSome =
      (decodeTarget (4,0) (x[4]?.getD (-1))).isSome
    rw [Array.set!,Array.getElem?_setIfInBounds]
    simp [ne,Ne.symm ne]

def usable (x : Raw) := targetCodes x && retainedKing x

def RowWise (n : Nat) :=
  ∀ x ∈ generatedRows n, ∀ y ∈ Chess.Cpp.alternatives x, targetCodes y=true →
    Rates (load y) (fromInput y (Propose.pot y)).tg →
    Header (load y) (fromInput y (Propose.pot y)) →
    (fromInput y (Propose.pot y)).tg (4,0)≠none →
    Physical.Changes (load y) (fromInput y (Propose.pot y)) ∧
    Physical.Round (load y) (fromInput y (Propose.pot y))

theorem row_verified (size : n=17 ∨ n=18)
    (sim : RowWise n)
    (grid : Load.boardPrices BitSearch.geometry=true)
    (ok : checkAll n (checkedRow n)=true) :
    CheckedFiles n ((generatedRows n).filter usable) Propose.pot slot := by
  apply verified
  · intro q l cs st sub ms pl len lim ini ready
    obtain ⟨y,mem,fit,_⟩ := chooseRow ready.gen.through ready.spec Propose.pot
    refine List.mem_filter.mpr ⟨exhaustive size _ _ _ _ _ _ pl len lim ini ready,
      Bool.and_eq_true_iff.mpr ⟨printed_codes ready.spec,?_⟩⟩
    rw [←variant_king mem]
    exact Option.isSome_iff_ne_none.mpr fit.kingLive
  rw [checkAll_eq] at ok
  apply List.all_eq_true.mpr
  intro x mem
  obtain ⟨found,both⟩ := List.mem_filter.mp mem
  obtain ⟨code,king⟩ := Bool.and_eq_true_iff.mp both
  have h := List.all_eq_true.mp ok x found
  rw [checkedRow,if_pos code] at h
  have reps : Physical.Covers load Propose.pot (Chess.Cpp.alternatives x) n := by
    intro y actual
    have v := variant_codes code actual
    have keep : (fromInput y (Propose.pot y)).tg (4,0)≠none :=
      Option.isSome_iff_ne_none.mp ((variant_king actual).trans king)
    obtain ⟨step,round⟩ := sim x found y actual v (config_rates grid v _) (header _ _ _) keep
    have geo : (load y).g=BitSearch.geometry := (parts _ _ _).2.2.2
    exact Physical.ready (by rw [geo];exact Site.Table.checked) keep step
      (config_rates grid v _) (header _ _ _) round _
  have localCases : Cases load n (Chess.Cpp.alternatives x) := by
    intro y _
    have geo : (load y).g=BitSearch.geometry := (parts _ _ _).2.2.2
    have stable := row_preserved Site.actualRule _ geo
    exact ⟨rowMask_setup _ _,runs stable _ _,fun _ => runs stable _ _⟩
  rw [fastVerify,fastRestart_eq size localCases,Physical.restart size reps slot] at h
  exact h

theorem row_minimum 
    (odd : RowWise 17) (even : RowWise 18) (ok : accelerated=true) :
    LeastStalemate 19 := by
  change (Load.boardPrices BitSearch.geometry &&
    Joint.checkTogether (checkedRow 17) (checkedRow 18))=true at ok
  rw [Joint.joint_eq] at ok
  obtain ⟨grid,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
  exact minimum_of_files (row_verified (.inl rfl) odd grid left)
    (row_verified (.inr rfl) even grid right)

#print axioms row_minimum
end Chess.Generator.Scan
