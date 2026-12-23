import Replay
import RapidCoverage
namespace Chess.Generator.Scan.Contrary
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp Rapid
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def validSeed (b : Seed) : Bool :=
  decide (b.sh ∈ batches ∧
          b.slots ∈ Pawnset.calls b.sh.1 pawns {rem:=b.sh.2} ∧
          b.cs ∈ modes ∧
          b.k ∈ (squares.filter fun k => decide
            (k ∉ Pawnset.taken b.slots ∧ b.sh.2 + trip officerDistance b.cs k (4,0) king ≤ 9)) ∧
          b.act ∈ Endpos.subsets officers)

def goodSeed (a c : List Raw) (b : Seed) : Bool :=
  b.entries.all (runChecks (Ticket.index a) (Ticket.index c) b)

theorem eachSeed {a c : List Raw} (h : Ticket.cover a c=true)
    (b : Seed) (hb : validSeed b=true) : goodSeed a c b=true := by
  unfold validSeed at hb
  obtain ⟨hs,hp,hm,hk,ha⟩ := of_decide_eq_true hb
  unfold Ticket.cover Joint.checkTogether at h
  have test := List.all_eq_true.mp h _ hs
  rw [Joint.checkPart, scanCalls_eq] at test
  have eq := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp test _ hp) _ hm) _ hk
  rw [←kingStep_eq (runChecks (Ticket.index a) (Ticket.index c)) _ _
      (fun _ _ => by rw [runChecks_eq]),runKing_eq] at eq
  exact List.all_eq_true.mp eq _ ha

theorem missing {a c : List Raw} {b : Seed}
    (hb : validSeed b=true) (bad : goodSeed a c b=false) : Ticket.cover a c=false := by
  cases h : Ticket.cover a c with
  | false => rfl
  | true => exact Bool.noConfusion (bad.symm.trans (eachSeed h b hb))

#print axioms missing
end Chess.Generator.Scan.Contrary

namespace Chess.Generator.Scan.Contrary
def witness : Seed := ⟨(true,2),[8,-1,18,-1,12,13,21,15],none,(5,0),
  [(0,0),(1,0),(2,0),(3,0),(6,0)]⟩

theorem valid : validSeed witness=true := by native_decide
theorem fail : goodSeed Replay.odd Replay.even witness=false := by native_decide
theorem failure : Ticket.cover Replay.odd Replay.even=false := missing valid fail
#check failure
#print axioms failure
end Chess.Generator.Scan.Contrary
