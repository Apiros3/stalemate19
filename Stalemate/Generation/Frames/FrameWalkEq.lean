import Stalemate.Generation.Frames.FrameWalk
import Stalemate.Generation.Frames.FrameNumbers
namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open scoped Chess.Generator.Scan.Run
open BitSearch.Fast
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000

namespace Frame
variable (f : Frame)

theorem first_eq : f.first=f.x.pick := by
  have good (l : List Sq) (sub : ∀ s∈l,s∈squares) :
      l.find? (fun t => bit f.req (index t)) = l.find? (fun t => decide (f.x.s.req t)) := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      have e : bit f.req (index s) = decide (f.x.s.req s) := by
        apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]
        exact f.rr _ (sub _ List.mem_cons_self)
      rw [List.find?_cons,List.find?_cons,e,ih (fun a ha => sub _ (List.mem_cons_of_mem _ ha))]
  exact good bitOrder (fun s hs => (Groups.mem_bits s).mp hs)

theorem size_eq : f.size=f.x.size := f.rr.card
theorem cap_eq : f.cap=capD f.x.s.caps := (f.rc.inter lower).card
theorem tax_eq : f.tax=taxD f.x.s.caps := (f.rc.inter taxRep).card
theorem save_eq : f.save=f.x.save := by
  rw [save,cap_eq,size_eq,(f.rr.inter f.rc).card];rfl

theorem slack_eq : f.slack=f.x.slack := by rw [slack,size_eq];rfl
theorem check_eq (d : Nat) : f.check d=f.x.check d := by
  rw [check,size_eq,cap_eq,tax_eq,save_eq];rfl

theorem terminal_eq : f.terminal=f.x := by
  have unique {x y : Run} (w : x.s=y.s) : x=y := by
    cases x;cases y;cases w;congr <;> exact Subsingleton.elim ..
  apply unique
  simp only [terminal,Victim.Exec.cache_eq]

theorem noPiece_eq {t : Sq} (ht : t∈squares) : f.noPiece t=true ↔ ¬f.x.s.occ t := by
  rw [noPiece,Bool.not_eq_true',Bool.eq_false_iff]
  exact not_congr (f.ro _ ht)

theorem needed_eq (cs : Option Bool) (k i t : Sq) :
    (BitSearch.pop (f.required k i t):Int)=(f.x.put cs k i t).size :=
  (f.place cs k i t).rr.card

theorem branches_eq (cs : Option Bool) (k : Sq) : (f.branches cs k).map Frame.x=f.x.branches cs k := by
  have lost : (if f.x.pick=none then f.x.s.act.head?.toList.map f.drop else []).map Frame.x =
      (if f.x.pick=none then f.x.s.act.head?.toList.map f.x.drop else []) := by
    split
    · rw [List.map_map];rfl
    · rfl
  simp only [branches,Run.branches,first_eq,slack_eq]
  split
  · exact lost
  · rw [List.map_append,lost,List.map_flatMap]
    apply congrArg
    congr 1
    funext i
    rw [List.map_flatMap]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro t ht
    simp only [noPiece_eq f ht,needed_eq f cs]
    split
    · split <;> rfl
    · rfl

theorem search_eq (cs : Option Bool) (k : Sq) (d : Nat) (onDone : Run → Bool) (fuel : Nat) :
    search cs k d onDone fuel f=scanWalk cs k d onDone fuel f.x := by
  induction fuel generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [search,scanWalk,check_eq,first_eq,terminal_eq,←branches_eq,List.all_map]
    have same : search cs k d onDone n=scanWalk cs k d onDone n ∘ Frame.x := funext ih
    rw [same]
end Frame

theorem rapidWalk_eq (cs : Option Bool) (k : Sq) (d : Nat) (onDone : Run → Bool)
    (fuel : Nat) (y : Run) :
    rapidWalk cs k d onDone fuel y=scanWalk cs k d onDone fuel y :=
  Frame.search_eq (frame y) cs k d onDone fuel
#print axioms rapidWalk_eq
end Chess.Generator.Scan.Rapid
