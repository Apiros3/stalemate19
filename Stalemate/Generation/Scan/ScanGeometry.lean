import Stalemate.Generation.Filters.PostInput
import Stalemate.Generation.Scan.ScanPieces

/-! Effective cover geometry from the 23 integer columns. -/
namespace Chess.Generator.Scan.Geo
open Kind Ledger Endpoint Reconstruct Chess.Cpp Chess.Post Chess.Generator.Cpp
open scoped Chess.Generator.Scan
variable (row : Raw) (a t : Sq) (z : Kind)


scoped instance dPins : DecidablePred (Match.input row).pins := fun _ => by
  simp only [Match.input]; infer_instance
scoped instance dCaps : DecidablePred (Match.input row).caps := fun _ => by
  simp only [Match.input]; infer_instance
scoped instance dFriends : DecidablePred (Match.input row).friends := fun _ => by
  simp only [Match.input,Match.seated]; infer_instance
scoped instance dEscape : DecidablePred (Match.input row).escape := fun _ => by
  unfold Cover.Input.escape; infer_instance
scoped instance dLine (k a t : Sq) : Decidable (line k a t) := by unfold line; infer_instance
scoped instance dAlign : Decidable ((Match.input row).align t z) := by
  unfold Cover.Input.align; split <;> infer_instance

def obs (row : Raw) (t : Sq) := decide (((Match.input row).friends t ∨
  (Match.input row).caps t) ∧ t≠(Match.input row).king)
theorem obs_eq : obs row = (Match.input row).obs := by
  funext u; unfold obs Cover.Input.obs; congr 1
scoped instance dAttack : Decidable ((Match.input row).attack a z t) := by
  unfold Cover.Input.attack; rw [←obs_eq]; infer_instance
scoped instance dRay : DecidablePred ((Match.input row).ray t) := fun u => by
  unfold Cover.Input.ray; rw [←obs_eq]; infer_instance
scoped instance dShared : DecidablePred ((Match.input row).shared t) := fun _ => by
  unfold Cover.Input.shared; infer_instance
scoped instance dSingle : DecidablePred (Match.input row).single := fun u =>
  decidable_of_iff ((Match.input row).caps u ∧ ¬∃ v ∈ pinList row, (Match.input row).ray v u) Iff.rfl
scoped instance dHidden : Decidable (Hidden (Match.input row).king (Match.input row).pins a) :=
  decidable_of_iff (∃ v ∈ pinList row, between v (Match.input row).king a=true) Iff.rfl
scoped instance dSomeKind (p : Kind → Prop) [DecidablePred p] : Decidable (∃ k, p k) :=
  decidable_of_iff (∃ k ∈ Cover.kinds, p k)
    ⟨fun ⟨k,_,h⟩ => ⟨k,h⟩,fun ⟨k,h⟩ => ⟨k,by cases k <;> decide,h⟩⟩
scoped instance dRaw : Decidable ((Match.input row).raw a) := by unfold Cover.Input.raw; infer_instance
scoped instance dFree : DecidablePred (Match.input row).free := fun _ => by
  unfold Cover.Input.free; infer_instance
scoped instance dUnscreenable (k : Sq) : Decidable (Unscreenable z a k) := by
  unfold Unscreenable; infer_instance

def jobs (row : Raw) :=
  (Branch.bitOrder.filter (fun u => decide ((Match.input row).pins u))).map Cover.Job.pin ++
  (Branch.bitOrder.filter (fun u => decide ((Match.input row).single u))).map Cover.Job.single

theorem jobs_eq : jobs row = Cover.jobs (Match.input row) := by
  unfold jobs Cover.jobs
  congr 3 <;> funext u <;> congr 1

#print axioms jobs_eq
end Chess.Generator.Scan.Geo
