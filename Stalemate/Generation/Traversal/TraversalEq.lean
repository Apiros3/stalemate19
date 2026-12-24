import Stalemate.Generation.Traversal.TraversalEngine
import Stalemate.Generation.Traversal.TraversalWalkEq
import Stalemate.Generation.Traversal.TraversalEndEq
import Stalemate.Generation.Frames.FrameCoverage

namespace Chess.Generator.Scan.Sprint
open Chess.Kind Ledger Endpoint Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp Chess.Post
open Rapid
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem inspect_eq (n : Nat) (go : CheckRow) (x : Run) (cs : Option Bool)
    (d u : Nat) (sub : List Sq) (db : DecidablePred (block x.s sub)) (dr : DecidablePred (requested x.s sub))
    (k : Sq) :
    inspect n go x cs d u sub db dr=checkOffer n go ⟨x,sub,k,cs,d,u⟩ := by
  simp only [inspect,filing_eq,BoardView.simple_eq,BoardView.checks_eq,Check.Fast.checks_eq,
    Plain.Fast.quick_eq,Match.Scan.Fast.sprint_eq,checkOffer,Proposal.accept,Proposal.raw]
  split
  · next h => simp only [h,Bool.true_and]
  · next h => simp only [Bool.eq_false_iff.mpr h,Bool.false_and,Bool.false_eq_true,if_false]

private theorem singleCheck (n : Nat) (go : CheckRow) (x : Run) (cs : Option Bool) (k : Sq)
    (d u : Nat) (sub : List Sq) :
    (if x.plans k sub d u=true ∧ (u:Int) ≤ (x.s.w:Int)-(18-(n:Int)) then
        [Proposal.mk x sub k cs d u] else []).all (checkOffer n go) =
      (if x.plans k sub d u then
        if (u:Int) ≤ (x.s.w:Int)-(18-(n:Int)) then checkOffer n go ⟨x,sub,k,cs,d,u⟩ else true
       else true) := by
  by_cases h : x.plans k sub d u=true <;>
    by_cases m : (u:Int) ≤ (x.s.w:Int)-(18-(n:Int)) <;> simp [h,m]

private theorem allEq {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x,p x=q x) :
    l.all p=l.all q := by rw [funext h]

theorem together_eq (odd even : CheckRow) (cs : Option Bool) (k : Sq) (d : Nat)
    (x : Run) (ss : List (List Sq)) :
    together odd even cs k d x ss =
      ((Rapid.ready x 17 cs k d ss).all (inspectOffer 17 odd) &&
       (Rapid.ready x 18 cs k d ss).all (inspectOffer 18 even)) := by
  have hc : (priceThunk x cs).get=soloFee x cs := rfl
  simp only [together,hc,Rapid.ready,feasible_eq,planning_eq,soloFee_eq,
    Rapid.inspect_eq,Scan.flat,← Joint.distribute,inspect_eq _ _ _ _ _ _ _ _ _ k]
  apply allEq
  intro sub
  by_cases h : x.plans k sub d 0=true
  · simp only [h,if_true,Scan.flat,←Joint.distribute]
    apply allEq
    intro u
    simp only [singleCheck]
    cases x.plans k sub d u <;> simp
  · simp [h]

theorem endpoint_eq (odd even : CheckRow) (cs : Option Bool) (k : Sq) (d : Nat) (f : Frame) :
    endpoint odd even cs k d f=Rapid.terminal odd even cs k d f.terminal := by
  simp only [endpoint,fastFrameEnd_eq,Rapid.Sprint.terminal16_eq,together_eq,Rapid.terminal]
  cases endDirect f.terminal k <;> rfl

theorem search_eq (odd even : CheckRow) (b : Seed) (f : Frame) :
    search odd even b f = runChecks odd even b f.x := by
  simp only [search,runChecks,rapidWalk_eq]
  exact sprintSearch_eq _ _ _ _ _ (endpoint_eq odd even b.cs b.k _) _ _

theorem slots_eq (odd even : CheckRow) (sh : Bool × Nat) : slots odd even sh=Split.finish odd even sh := by
  funext ls
  rw [slots,sprintAll_eq _ _ (search_eq odd even),←Rapid.slots_eq,closeSlots]

theorem work_eq (f g : CheckRow) (w : Split.Work) : work f g w=Split.run f g w := by
  simp only [work,Split.run,calls_eq,slots_eq]
#print axioms work_eq
end Chess.Generator.Scan.Sprint
