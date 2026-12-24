import Stalemate.Generation.Frames.FrameWalkEq
import Stalemate.Generation.Frames.FrameAll
import Stalemate.Generation.Frames.FrameSegments
namespace Chess.Generator.Scan.Rapid
open Chess.Cpp
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

open Chess.Post Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp
theorem runChecks_eq (odd even : CheckRow) : runChecks odd even=original odd even := by
  funext b y
  simp only [runChecks,cachedTotal_eq,rapidWalk_eq,original,terminal,endDirect_eq,ready_eq,inspect_eq]
  apply congrArg (fun f => scanWalk b.cs b.k b.totalPrice f (y.s.act.length+1) y)
  funext x
  simp only [terminal,endDirect_eq,ready_eq,inspect_eq]

#print axioms runChecks_eq
theorem slots_eq (f g : CheckRow) (sh : Bool × Nat) : closeSlots f g sh = Split.finish f g sh := by
  funext slots
  rw [closeSlots,runAll_eq _ f g (fun _ _ => by rw [runChecks_eq])]
  rfl

theorem work_eq (f g : CheckRow) (w : Split.Work) :
    runWork f g w = Split.run f g w := by
  simp only [runWork,Split.run,calls_eq,slots_eq]

theorem selected (a b : List Raw) (i : Nat) (p : List Nat) :
    branchAt (Ticket.index a) (Ticket.index b) i p = Ticket.part a b i p := by
  simp only [Ticket.part,branchAt,work_eq]
  cases Split.select i p <;> rfl

theorem portion_eq (a b : List Raw) (i : Nat) (p : List Nat) :
    portion a b i p = Ticket.part a b i p := selected _ _ _ _

theorem range_eq (a b : List Raw) (i : Nat) (p : List Nat) (j k : Nat) :
    portionRange a b i p j k = Ticket.rangeOK (Ticket.inside a b i p) j k := by
  simp only [portionRange,Ticket.inside,selected]
  rfl

theorem batch_eq (a b : List Raw) (j k : Nat) :
    batchRange a b j k = Ticket.rangeOK (Ticket.top a b) j k := by
  simp only [batchRange,Ticket.top,selected]
  rfl

#print axioms portion_eq
#print axioms range_eq
#print axioms batch_eq
end Chess.Generator.Scan.Rapid
