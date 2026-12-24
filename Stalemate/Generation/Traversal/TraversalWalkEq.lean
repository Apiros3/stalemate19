import Stalemate.Generation.Traversal.TraversalPromotionEq
import Stalemate.Generation.Traversal.TraversalGuideEq
import Stalemate.Generation.Traversal.TraversalWalk
import Stalemate.Generation.Traversal.TraversalMoveEq
import Stalemate.Generation.Frames.FrameWalkEq
namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
set_option maxHeartbeats 1300000
set_option maxRecDepth 26000

theorem sprintSearch_eq (cs : Option Bool) (k : Sq) (d : Nat)
    (onDone : Frame → Bool) (orig : Run → Bool) (same : ∀ f, onDone f=orig f.terminal)
    (fuel : Nat) (f : Frame) :
    sprintSearch cs k d onDone fuel f=scanWalk cs k d orig fuel f.x := by
  rw [←Frame.search_eq]
  induction fuel generalizing f with
  | zero => rfl
  | succ n ih =>
    have h : f.first=none ↔ f.req=0 := by
      rw [←Sprint.next_eq,Sprint.next]
      split <;> simp_all only [if_true,if_false,reduceCtorEq,iff_self,not_false_eq_true]
    simp only [sprintSearch,Frame.search,h,same,Sprint.leap_eq,Sprint.advance_eq,funext ih]

theorem sprintWalk_eq (cs : Option Bool) (k : Sq) (d : Nat)
    (onDone : Frame → Bool) (orig : Run → Bool) (same : ∀ f, onDone f=orig f.terminal)
    (fuel : Nat) (y : Run) :
    sprintWalk cs k d onDone fuel y=scanWalk cs k d orig fuel y :=
  sprintSearch_eq cs k d onDone orig same fuel (frame y)

theorem sprintCommit_eq (fn : Framed) (orig : Callback)
    (same : ∀ b f, fn b f = orig b f.x)
    (b : Seed) (y : Budget) (z : Officer)
    (hy : y=prepare b) (hz : z=encoded b) :
    sprintCommit fn b y z hy hz = commit orig b y z hy hz := by
  simp only [sprintCommit,commit,promotions_eq,same]
  rfl

theorem sprintAll_eq (fn : Framed) (orig : Callback)
    (same : ∀ b f, fn b f = orig b f.x) (sh : Bool × Nat) (slots : List Int) :
    sprintAll fn sh slots = runAll orig sh slots := by
  have h (cs) : sprintTight fn sh slots (fixed sh slots) rfl cs =
      runTight orig sh slots (fixed sh slots) rfl cs := by
    funext k
    simp only [sprintTight,runTight,sprintCommit_eq fn orig same]
  simp only [sprintAll,runAll,h]

#print axioms sprintSearch_eq
#print axioms sprintWalk_eq
#print axioms sprintAll_eq
end Chess.Generator.Scan.Rapid
