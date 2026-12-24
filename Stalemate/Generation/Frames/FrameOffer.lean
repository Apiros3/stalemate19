import Stalemate.Generation.Frames.FrameBits
namespace Chess.Generator.Scan.Rapid
open Chess.Kind Chess.Ledger Chess.Endpoint Chess.Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp
open scoped Run Geo
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

open Chess.Generator.Scan.Run
open Chess.Cpp.Victim
private theorem uniqueDecision (p : Prop) (d e : Decidable p) : @decide p d = @decide p e := by rw [Subsingleton.elim d e]

variable (x : Run) (k : Sq) (sub : List Sq)
def planning (d u : Nat) (db : DecidablePred (block x.s sub)) (dr : DecidablePred (requested x.s sub)) :=
  letI := db
  letI := dr
  let bl := block x.s sub
  let req := requested x.s sub
  decide (capD bl + x.s.d + max 0 (x.s.losses-x.s.w) ≤ 9 ∧
    capD bl + d + taxD bl ≤ 9 ∧
    (∀ t ∈ squares, req t → ∀ a ∈ squares, between t k a=true → ¬bl a) ∧
    billD true k bl req + d ≤ 9 ∧
    billD false k bl req + x.s.d + max 0 (x.s.losses-x.s.w) ≤ 9 ∧
    u ≤ x.s.w ∧
    billD false k bl req + x.s.d + max 0 (x.s.losses-x.s.w+u) ≤ 9)

def filing (n : Nat) (cs : Option Bool) (u : Nat)
    (db : DecidablePred (block x.s sub)) (dr : DecidablePred (requested x.s sub)) : Raw :=
  letI := db
  letI := dr
  (origins.map x.s.output ++ [cm cs,(x.s.w:Int)-(18-(n:Int)),
    pack (requested x.s sub),pack (block x.s sub),
    x.s.d,(drops true (origins.map x.s.output):Int)-x.s.d,u]).toArray

def finishTest (db : DecidablePred (mustBlock x.s k)) : Bool :=
  letI := db
  letI : ∀ t, Decidable (threats x.s (mustBlock x.s k) t) :=
    @threatsAt x (mustBlock x.s k) db
  decide (x.s.losses < 9 ∧ x.s.losses + capD x.s.caps + x.s.d - x.s.w ≤ 9 ∧
    (∀ t ∈ squares, askOfficer x.s t → Endpoint.Screen x.s.occ k t) ∧
    (∀ t ∈ squares, ∀ z ∈ kinds, askPromo x.s t z → MayIgnore x.s.occ k t z) ∧
    (∀ t ∈ squares, threats x.s (mustBlock x.s k) t → pot x.s k t) ∧
    capD (mustBlock x.s k) + x.s.d + max 0 (x.s.losses-x.s.w) ≤ 9 ∧
    capD (mustBlock x.s k) + x.s.d + taxD (mustBlock x.s k) ≤ 9)

theorem planning_eq (d u : Nat) (db : DecidablePred (block x.s sub)) (dr : DecidablePred (requested x.s sub)) :
    planning x k sub d u db dr = x.plans k sub d u := by
  rw [Subsingleton.elim db (Run.dBlock x sub),Subsingleton.elim dr (Run.dReq x sub)]
  rfl

theorem filing_eq (n : Nat) (cs : Option Bool) (u : Nat)
    (db : DecidablePred (block x.s sub)) (dr : DecidablePred (requested x.s sub)) :
    filing x sub n cs u db dr=x.row n cs sub u := by
  rw [Subsingleton.elim db (Run.dBlock x sub),Subsingleton.elim dr (Run.dReq x sub)]
  rfl

theorem finishTest_eq (db : DecidablePred (mustBlock x.s k)) :
    finishTest x k db=x.endChecks k := by
  rw [Subsingleton.elim db (Run.dMust x k)]
  unfold finishTest endChecks
  dsimp only
  apply uniqueDecision

def endList :=
  if finishTest x k ((predTable _ (cheapMust x k)).read) then
    (x.choices k).filter fun ss =>
      let db := (predTable _ (cheapBlock x ss)).read
      letI : ∀ t, Decidable (threats x.s (block x.s ss) t) :=
        @threatsAt x (block x.s ss) db
      decide (∀ t ∈ squares, threats x.s (block x.s ss) t → pot x.s k t)
  else []

theorem endList_eq : endList x k=x.endpos k := by
  rw [endList,finishTest_eq,Run.endpos]
  congr 2
  funext t
  apply uniqueDecision

def fee (x : Run) (n : Nat) (cs : Option Bool) (sub : List Sq) (db : DecidablePred (block x.s sub)) (dr : DecidablePred (requested x.s sub)) : List Nat :=
  (Chess.Cpp.alternatives (filing x sub n cs 0 db dr)).flatMap fun xs =>
    let tg := rowTargets xs
    affordable cs (position tg) (identities tg) x.s.w

theorem fee_eq (n : Nat) (cs : Option Bool) (db : DecidablePred (block x.s sub)) (dr : DecidablePred (requested x.s sub)) :
    fee x n cs sub db dr=x.fees n cs sub := by
  rw [fee,filing_eq];rfl

def emit (x : Run) (n : Nat) (cs : Option Bool) (k : Sq) (d : Nat) (ss : List (List Sq)) :=
  ss.flatMap fun sub =>
    let db := (predTable _ (cheapBlock x sub)).read
    let dr := (predTable _ (needAt x sub db)).read
    if planning x k sub d 0 db dr then
      (fee x n cs sub db dr).flatMap fun u =>
        if planning x k sub d u db dr ∧ (u:Int) ≤ (x.s.w:Int)-(18-(n:Int)) then
          [Proposal.mk x sub k cs d u]
        else []
    else []

theorem emit_eq (n : Nat) (cs : Option Bool) (d : Nat) :
    emit x n cs k d (endList x k)=x.offer n cs k d := by
  simp only [emit,endList_eq,planning_eq,fee_eq,Run.offer]
#print axioms emit_eq
end Chess.Generator.Scan.Rapid
