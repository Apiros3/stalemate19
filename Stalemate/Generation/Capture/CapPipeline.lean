import Stalemate.Generation.Capture.CapSteps
import Stalemate.Generation.Capture.CapAlias
import Stalemate.Generation.Filters.PostPipeline
import Stalemate.Search.Victims.VictimAudit

/-! Capture safeguards from the raw candidate alone. The `CapAlias`
    theorem proves that interpreting a promotion as a rook or a queen
    gives the same sweep, so the stored row suffices. -/
namespace Chess.Post.Capture
open Ledger Cpp Cpp.Survivor Generator.Cpp Reconstruct Kind

def plan (row : Raw) := (Victim.Exec.evaluateRow row).2
def base (row : Raw) := (Victim.Exec.evaluateRow row).1
def concrete (row : Raw) := metric (plan row)

variable {q : Pos} {l : Labels} {st : GState} {sub : List Sq}
    {row : Raw} {n : Nat} {cs : Option Bool} {i : Cover.Input}

theorem safe (f : Surface) : Guard.Safe f (sheet (metric f)) :=
  ⟨fun _ hs _ occ => starts _ hs occ,fun _ _ _ => legal f,joint f⟩

theorem high (row : Raw) : High (plan row) := by
  rw [plan,Victim.Exec.evaluateRow_eq]
  exact fun _ h => Victim.result_pos h

theorem selected (h : ThroughPlans q l cs st sub) (pr : Printed n st sub cs q l row) :
    plan row = Victim.surface cs q l (getF row 17) ∧
    base row = (Victim.result cs q l (getF row 17)).base := by
  let u : Raw → Potential := fun _ => ⟨0, fun _ _ => 0⟩
  obtain ⟨x,mem,_,mode,_,ag⟩ := chooseRow h pr u
  obtain ⟨w,c⟩ := Fold.same mem
  simp only [plan,base,Victim.Exec.evaluateRow_eq,←w,←c,
    Victim.row_surface mem ag h.actual.ok.valid mode,Victim.row_costs mem ag h.actual.ok.valid mode,
    and_self]

theorem capture (h : ThroughPlans q l cs st sub) (pr : Printed n st sub cs q l row)
    (v : Cover.Valid i q) :
    Guard.Capture (concrete row) cs q l i row := by
  refine ⟨rfl,?_,fun _ _ => fares (high row) v⟩
  rw [← (selected h pr).1]
  exact safe _

theorem ready (x : ReadyRow n (cppPaths.paths cs (actual q l)) q l cs st sub) :
    let r := recordRow n q l cs st sub
    Guard.Capture (concrete r) cs q l (atEnd q st sub) r :=
  capture x.gen.through x.spec (Cover.atCall x.gen.through)

theorem remaining
    (pay : ∀ q l cs st sub ms, Plans cs (startAt n) birth ms q l →
      2≤ms.length → ms.length≤n →
      ReadyRow n (cppPaths.paths cs (actual q l)) q l cs st sub →
      let x := recordRow n q l cs st sub
      ∀ r, Persons q l r → ∃ m, Match.Schedule x q r (freeWhite x).toNat (leftQuiet st) m) :
    Remaining n concrete :=
  ⟨fun _ _ _ _ _ _ _ _ _ h => ready h,pay⟩

#print axioms ready
#print axioms remaining
end Chess.Post.Capture
