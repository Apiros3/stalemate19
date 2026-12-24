import Stalemate.Generation.Scan.ScanSolve
import Stalemate.Generation.Matching.ScanMatch
import Stalemate.Generation.Capture.WeightedCover
import Stalemate.Certificate.Batch
/-! End-to-end soundness of candidate generation. All cut computations are
    made from the pawn shard and branch data alone. An archive can be checked
    by containment, or the generated list can be used directly. -/
namespace Chess.Generator.Scan
open Chess.Cpp Chess.Cpp.Survivor Chess.Post Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp

def Proposal.accept (p : Proposal) (n : Nat) : Bool :=
  let row := p.raw n
  decide (0≤freeWhite row ∧ p.price≤9) &&
  Plain.test row (9-(p.price:Int)) &&
  Check.fourTests row p.x.s p.price &&
  Match.Scan.test row (freeWhite row).toNat (leftQuiet p.x.s) (9-p.price)

def rowsOf (n : Nat) (sh : Bool × Nat) : List Raw :=
  ((shard n sh).filter fun p => p.accept n).map fun p => p.raw n

def generatedRows (n : Nat) := batches.flatMap (rowsOf n)

theorem remaining {n : Nat} (size : n=17 ∨ n=18) : Remaining n Capture.concrete :=
  Capture.remaining (payments size)

theorem exhaustive {n : Nat} (size : n=17 ∨ n=18) :
    Victim.Retains n (generatedRows n) := by
  intro q l cs st sub ms pl len lim ini ready
  obtain ⟨x,rfl,em⟩ := emits ready ini
  obtain ⟨sh,mem,inBranch⟩ := List.mem_flatMap.mp em
  have h := ready.gen.through
  have cost := details size (remaining size) pl len lim ready
  have a := Guard.accepted size pl len lim ready cost
  let row := recordRow n q l cs x.s sub
  let p : Proposal := ⟨x,sub,q.royal white,cs,drops true (signature q l),
    used (cppPaths.paths cs (actual q l)) cs q l x.s.w⟩
  have eq : p.raw n=row := Run.row_eq _ _ _ _ _
  have plain : Plain.test row (9-(drops true (signature q l):Int))=true := by
    have first : startAt n=start ∨ startAt n=darkStart := by
      rcases size with rfl|rfl
      · exact .inr rfl
      · exact .inl rfl
    apply Plain.test_ok (q:=q)
    · rw [Match.input_eq ready.spec h]
      exact Cover.atCall h
    · rw [Match.input_eq ready.spec h]
      exact Cover.fromPlans h pl.trace first (by omega)
  have weighted := Check.fourTests_ok h ready.spec a.covers
  have matching := Match.Scan.test_passes size pl len lim ready
  have ok : p.accept n=true := by
    simp only [Proposal.accept,eq,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨a.white,a.black⟩,plain⟩,weighted⟩,matching⟩
  exact List.mem_flatMap.mpr ⟨sh,mem,List.mem_map.mpr ⟨p,List.mem_filter.mpr
    ⟨inBranch,ok⟩,eq⟩⟩

theorem exhaustive_both : Victim.Retains 17 (generatedRows 17) ∧
    Victim.Retains 18 (generatedRows 18) := ⟨exhaustive (.inl rfl),exhaustive (.inr rfl)⟩

#print axioms remaining
#print axioms exhaustive_both
end Chess.Generator.Scan
