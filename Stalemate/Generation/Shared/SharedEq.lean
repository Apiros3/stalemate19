import Stalemate.Generation.Shared.SharedEngine
import Stalemate.Generation.Shared.SharedInput
import Stalemate.Generation.Shared.SharedPlanEq
import Stalemate.Generation.Shared.SharedWalkEq
import Stalemate.Generation.Traversal.TraversalEq

namespace Chess.Generator.Scan.Sprint
open Chess.Kind Ledger Endpoint Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp Chess.Post
open Rapid
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem reuse_eq (k : Int) (f : Int → Bool) : (reuse k f).run=f := by
  funext n
  simp only [reuse]
  split
  · next h => subst n;rfl
  · rfl

theorem pending (f : Unit → Bool) : (postpone f).get=f () := rfl

private theorem permute (t : Int → Bool) (a b : Int) (w x : Bool) :
    (w && t a && (decide (a=b) || t b) && x)=(t a && t b && w && x) := by
  by_cases h : a=b
  · subst b;cases w <;> cases t a <;> simp
  · cases w <;> cases t a <;> cases t b <;> simp [h]

private theorem form (p q w : Bool) (t : Int → Bool) (a b : Int) (x y : Bool) :
    (p && q && w && t a && (decide (a=b) || t b) && x && y) =
    (p && q && (t a && t b && w && x) && y) := by
  rw [←permute]
  simp only [Bool.and_assoc]

theorem review_eq (go : CheckRow) (x : Run) (cs : Option Bool) (k : Sq) (d u n : Nat) (sub : List Sq) :
    review (panel (x.row 18 cs sub u) x.s d) (x.row n cs sub u) x.s d go=
    checkOffer n go ⟨x,sub,k,cs,d,u⟩ := by
  have h := equalInput x cs sub u u 18 n
  have rates (s : Bool) : Rates.metric s (Rates.home (x.row 18 cs sub u))=Tables.metric s (x.row n cs sub u) := by
    rw [Rates.metric_eq,Tables.metric,Tables.metric,sameDelta x cs sub u 18 n]
  simp only [review,panel,adjusted,pending,reuse_eq,BoardView.rapidSimple_eq,BoardView.simple_eq,
    eqQuick h,Plain.Fast.quick_eq,BoardView.rushTrial_eq,BoardView.trial_eq,BoardView.assign_eq,
    Check.Fast.trial_eq,eqPruned h,rates,Capture.Sprint.prices_eq,
    Match.Scan.Fast.sprint_eq,checkOffer,Proposal.accept,Proposal.raw,Check.fourTests,freeWhite]
  rw [form]

theorem joined (odd even : CheckRow) (cs : Option Bool) (k : Sq) (d : Nat)
    (x : Run) (r : RushRows x) (ss : List (List Sq)) :
    rushTogether odd even cs k d x r ss=together odd even cs k d x ss := by
  have fee : rushPrice x cs=priceThunk x cs := by simp only [rushPrice,priceThunk,rushFee_eq]
  simp only [rushTogether,together,fee,rushFeasible_eq,feasible_eq,planning_eq,pair,
    rushFiling_eq,review_eq _ _ _ k,inspect_eq _ _ _ _ _ _ _ _ _ k]

theorem end_eq (odd even : CheckRow) (cs : Option Bool) (k : Sq) (d : Nat) :
    rushEndpoint odd even cs k d = endpoint odd even cs k d := by
  funext f
  simp only [rushEndpoint,endpoint,joined]

theorem runSeed_eq (odd even : CheckRow) :
    runSeed odd even=search odd even := by
  funext b f
  simp only [runSeed,priced,search,rushSearch_eq,end_eq]

theorem pricedCommit_eq (odd even : CheckRow) (b : Seed) (y : Budget) (z : Officer)
    (hy : y=Rapid.prepare b) (hz : z=encoded b) :
    pricedCommit odd even b y z hy hz=sprintCommit (runSeed odd even) b y z hy hz := by
  subst y
  rfl

theorem tight_eq (odd even : CheckRow) (sh : Bool × Nat) (ls : List Int)
    (f : Fixed) (hf : f=fixed sh ls) (cs : Option Bool) :
    pricedTight odd even sh ls f hf cs=sprintTight (runSeed odd even) sh ls f hf cs := by
  funext k
  simp only [pricedTight,sprintTight,pricedCommit_eq]

theorem agree (odd even : CheckRow) (sh : Bool × Nat) :
    rushSlots odd even sh=slots odd even sh := by
  funext ls
  simp only [rushSlots,slots,sprintAll,tight_eq,runSeed_eq]

theorem rushWork_eq (f g : CheckRow) (w : Split.Work) : rushWork f g w=Split.run f g w := by
  rw [←Sprint.work_eq]
  simp only [rushWork,work,agree]
#print axioms rushWork_eq
end Chess.Generator.Scan.Sprint
