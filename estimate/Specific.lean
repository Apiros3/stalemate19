import Failure
namespace Chess.Generator.Scan.Contrary
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp Rapid
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

def avoids (row : Raw) (b : Seed) : Bool :=
  b.entries.all (runChecks (fun _ => true) (fun r => decide (r ≠ row)) b)

theorem present {row : Raw} {b : Seed}
    (hb : validSeed b=true) (bad : avoids row b=false) : row ∈ generatedRows 18 := by
  apply Classical.byContradiction
  intro absent
  let g : CheckRow := fun r => decide (r ≠ row)
  have top : Joint.checkTogether (fun _ => true) g=true := by
    rw [Joint.joint_eq,checkAll_eq,checkAll_eq,Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr (fun _ _ => rfl), List.all_eq_true.mpr ?_⟩
    intro r hr
    exact decide_eq_true fun h => absent (h ▸ hr)
  unfold validSeed at hb
  obtain ⟨hs,hp,hm,hk,ha⟩ := of_decide_eq_true hb
  unfold Joint.checkTogether at top
  have test := List.all_eq_true.mp top _ hs
  rw [Joint.checkPart, scanCalls_eq] at test
  have eq := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp test _ hp) _ hm) _ hk
  rw [←kingStep_eq (runChecks (fun _ => true) g) _ _
      (fun _ _ => by rw [runChecks_eq]),runKing_eq] at eq
  have ok : avoids row b=true := List.all_eq_true.mp eq _ ha
  exact Bool.noConfusion (bad.symm.trans ok)

def row : Raw := #[6,14,-1,-1,5,5,-1,7,8,-1,18,-1,12,13,21,15,0,1,20480,612433920,1,0,0]
theorem occurs : avoids row witness=false := by native_decide
theorem generated : row ∈ generatedRows 18 := present valid occurs
theorem absent : row ∉ Replay.even := by native_decide
theorem gap : row ∈ generatedRows 18 ∧ row ∉ Replay.even := ⟨generated,absent⟩
#check gap
#print axioms present
#print axioms gap
end Chess.Generator.Scan.Contrary
