import Stalemate.Generation.Frames.FrameBranch
import Stalemate.Generation.Traversal.TraversalGeo
namespace Chess.Generator.Scan.Sprint
open Chess.Kind Ledger Endpoint Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp
open Rapid Run
open scoped Run Geo
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
variable (x : Run) (sub : List Sq)

@[noinline] def emitList :=
  (origins.filter fun i => decide (emitters x (Keys.dest (x.s.output i)) i)).map
    fun i => Keys.dest (x.s.output i)

theorem emitMem (t : Sq) : t ∈ emitList x ↔ ask x.s t := by
  rw [←ask_eq]
  simp only [emitList,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨hi,e⟩,rfl⟩
    exact ⟨i,hi,e⟩
  · rintro ⟨i,hi,e⟩
    have dest := e.2.1
    exact ⟨i,⟨hi,by rw [dest];exact e⟩,dest⟩

private theorem threat (t : Sq) (p : Mask) :
    (pawnOn x.s t ∧ (p (t.1+1,t.2+1) ∨ (0<t.1 ∧ p (t.1-1,t.2+1)))) ↔ threats x.s p t := by
    apply and_congr_right
    intro _
    constructor
    · rintro (on|⟨pos,on⟩)
      · exact ⟨_,on,rfl,by simp [Chess.one]⟩
      · exact ⟨_,on,rfl,by simp [Chess.one];omega⟩
    · rintro ⟨⟨a,b⟩,on,hb,eq⟩
      dsimp only at hb
      subst b
      simp [Chess.one] at eq
      rcases eq with rfl|left
      · exact .inl on
      · exact .inr ⟨by omega,by rw [show t.1-1=a by omega];exact on⟩

@[noinline] def requestList (db : DecidablePred (block x.s sub)) : PredBank (requested x.s sub) :=
  letI := db
  let pw := endpointPawns x
  let ls := emitList x
  let b := block x.s sub
  ⟨fun t => decidable_of_iff
    (t∈ls ∨ t∈sub ∨ (t∈pw ∧ (b (t.1+1,t.2+1) ∨ (0<t.1 ∧ b (t.1-1,t.2+1))))) (by
      simp only [pw,ls,emitMem,mem_endpointPawns,threat,requested,b])⟩

def beyond (k t : Sq) := squares.filter fun a => between a k t
def lines := Victim.Exec.cache fun k => Victim.Exec.cache (beyond k)
def lineSquares (k t : Sq) := (lines.run k).run t
theorem lineSquares_eq (k t : Sq) : lineSquares k t=squares.filter (fun a => between a k t) := by
  simp only [lineSquares,lines,Victim.Exec.cache_eq,beyond]

def chargePin (full : Bool) (k : Sq) (p : Mask) [DecidablePred p] (t : Sq) : Int :=
  let xs := lineSquares k t
  if !(xs.any fun a => decide (p a ∨ gratis k t a)) then
    if full then 1 + (if ∀ a ∈ xs, costly a then 1 else 0)
    else if ∀ a ∈ xs, 2≤a.2 then 1 else 0
  else 0

theorem chargePin_eq (full : Bool) (k : Sq) (p : Mask) [DecidablePred p] :
    chargePin full k p=pinD full k p := by
  funext t
  simp only [chargePin,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.any_eq_true,decide_eq_true_eq,lineSquares_eq,pinD,dueLine,line,allCostly,allAway,List.mem_filter,and_imp]
  have hi (a b : Prop) (da : Decidable a) (db : Decidable b) (c d : Int) (h : a ↔ b) : @ite Int a da c d=@ite Int b db c d := by cases propext h; rw [Subsingleton.elim da db]
  apply hi
  simp only [lineSquares_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.any_eq_true,decide_eq_true_eq,List.mem_filter]

def feasible (k : Sq) (d u : Nat) (db : DecidablePred (block x.s sub)) (dr : DecidablePred (requested x.s sub)) :=
  letI := db
  letI := dr
  let bl := block x.s sub
  let req := requested x.s sub
  let c := capD bl
  decide (c + x.s.d + max 0 (x.s.losses-x.s.w) ≤ 9) &&
    let tax := taxD bl
    decide (c+d+tax≤9) &&
      let ts := squares.filter fun t => decide (req t)
      decide (∀ t ∈ ts, ∀ a ∈ gap t k, ¬bl a) &&
      decide (c+tax+(ts.map (chargePin true k bl)).sum + d ≤ 9) &&
        let weak := c + 0 + (ts.map (chargePin false k bl)).sum
        decide (weak+x.s.d+max 0 (x.s.losses-x.s.w) ≤ 9 ∧
          u ≤ x.s.w ∧ weak+x.s.d+max 0 (x.s.losses-x.s.w+u) ≤ 9)

theorem feasible_eq (k : Sq) (d u : Nat) (db : DecidablePred (block x.s sub)) (dr : DecidablePred (requested x.s sub)) :
    feasible x sub k d u db dr=planning x k sub d u db dr := by
  apply Bool.eq_iff_iff.mpr
  simp only [feasible,planning,billD,chargePin_eq,gap_eq,Bool.and_eq_true,decide_eq_true_eq,
    List.mem_filter,and_imp,if_true,Bool.false_eq_true,if_false,and_assoc]

end Chess.Generator.Scan.Sprint
