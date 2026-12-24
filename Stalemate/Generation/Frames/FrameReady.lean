import Stalemate.Generation.Fees.FrameEndChecks
import Stalemate.Generation.Fees.FrameFee

/-! Compute requests from the active origins, keeping all logical
   predicates identical, including the off-board fallback. -/
namespace Chess.Generator.Scan.Rapid
open Chess.Kind Chess.Ledger Chess.Endpoint Chess.Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp
open scoped Run Geo
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

variable (x : Run) (sub : List Sq)
def emitters (t i : Sq) : Prop :=
  0 ≤ x.s.output i ∧ Keys.dest (x.s.output i)=t ∧
    ((i.2=0 ∧ x.s.maybe t ∧ exposed x.s t (baseKind i.1)) ∨
     (i.2=1 ∧ 64 ≤ x.s.output i ∧ exposed x.s t (Keys.piece i (x.s.output i))))

instance (t i : Sq) : Decidable (emitters x t i) := by unfold emitters; infer_instance

theorem ask_eq (t : Sq) : (∃ i∈origins, emitters x t i) ↔ ask x.s t := by
  constructor
  · rintro ⟨i,hi,pos,dst,askO|⟨p,prom,exp⟩⟩
    · exact .inl ⟨i,⟨hi,pos,dst⟩,askO⟩
    · exact .inr ⟨_,i,⟨hi,pos,dst⟩,p,prom,rfl,exp⟩
  · rintro (⟨i,⟨hi,pos,dst⟩,askO⟩|⟨z,i,⟨hi,pos,dst⟩,p,prom,rfl,exp⟩)
    · exact ⟨i,hi,pos,dst,.inl askO⟩
    · exact ⟨i,hi,pos,dst,.inr ⟨p,prom,exp⟩⟩

def requests (x : Run) (sub : List Sq) (db : DecidablePred (block x.s sub)) :
    DecidablePred (requested x.s sub) := fun t =>
  letI : Decidable (ask x.s t) := decidable_of_iff _ (ask_eq x t)
  letI : Decidable (threats x.s (block x.s sub) t) := @threatsAt x _ db t
  show Decidable (ask x.s t ∨ t∈sub ∨ threats x.s (block x.s sub) t) by infer_instance

def ready (x : Run) (n : Nat) (cs : Option Bool) (k : Sq) (d : Nat) (ss : List (List Sq)) :=
  ss.flatMap fun sub =>
    let db := (directBlock x sub).read
    let dr := (predTable _ (requests x sub db)).read
    if planning x k sub d 0 db dr then
      (fastFee x n cs sub db dr).flatMap fun u =>
        if planning x k sub d u db dr ∧ (u:Int) ≤ (x.s.w:Int)-(18-(n:Int)) then
          [Proposal.mk x sub k cs d u]
        else []
    else []

theorem ready_eq (n : Nat) (cs : Option Bool) (k : Sq) (d : Nat) :
    ready x n cs k d (endList x k)=x.offer n cs k d := by
  simp only [ready,endList_eq,planning_eq,fastFee_eq,fee_eq,Run.offer]

#print axioms ready_eq
end Chess.Generator.Scan.Rapid
