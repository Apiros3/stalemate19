import Stalemate.Generation.Frames.FrameReady
import Stalemate.Generation.Cover.CoverChecks
import Stalemate.Generation.Cover.MatchFast
import Stalemate.Generation.Frames.FrameWalk
import Stalemate.Bitboard.Loader.ProbeWalkFast
import Stalemate.Generation.Cover.PlainQuick
import Stalemate.Generation.Frames.FrameTight
import Stalemate.Generation.Frames.FrameOffer
import Stalemate.Generation.Fees.CostCalls
import Stalemate.Certificate.Replay.TicketRange
namespace Chess.Generator.Scan.Rapid
open Chess.Cpp Chess.Cpp.Survivor Chess.Post Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def inspectOffer (n : Nat) (go : CheckRow) (p : Proposal) :=
  let x := p.x
  let db := (directBlock x p.sub).read
  let dr := (predTable _ (requests x p.sub db)).read
  let row := filing x p.sub n p.cs p.u db dr
  if decide (0≤freeWhite row ∧ p.price≤9) &&
    Plain.Fast.quick row (9-(p.price:Int)) &&
    Check.Fast.checks row p.x.s p.price &&
    Match.Scan.Fast.test row (freeWhite row).toNat (leftQuiet p.x.s) (9-p.price)
  then go row else true

theorem inspect_eq (n : Nat) (go : CheckRow) : inspectOffer n go = checkOffer n go := by
  funext p
  simp only [inspectOffer,filing_eq,Check.Fast.checks_eq,Plain.Fast.quick_eq,Match.Scan.Fast.test_eq,checkOffer,Proposal.accept,Proposal.raw]

@[noinline] def terminal (odd even : CheckRow) (cs : Option Bool) (k : Sq) (d : Nat) := fun x : Run =>
  let ss := endDirect x k
  (ready x 17 cs k d ss).all (inspectOffer 17 odd) &&
  (ready x 18 cs k d ss).all (inspectOffer 18 even)

def runChecks (odd even : CheckRow) (b : Seed) (y : Run) :=
  let d := cachedTotal b
  rapidWalk b.cs b.k d (terminal odd even b.cs b.k d) (y.s.act.length+1) y

def closeSlots (odd even : CheckRow) (sh : Bool × Nat) (slots : List Int) :=
  runAll (runChecks odd even) sh slots

def runWork (odd even : CheckRow) (w : Split.Work) :=
  calls w.sh.1 w.todo w.state fun tail => closeSlots odd even w.sh (w.done ++ tail)

def portion (a b : List Raw) (i : Nat) (path : List Nat) :=
  match Split.select i path with
  | none => false
  | some w => runWork (Ticket.index a) (Ticket.index b) w


end Chess.Generator.Scan.Rapid
