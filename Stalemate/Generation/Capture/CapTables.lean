import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Capture.CapArcs
import Stalemate.Generation.Filters.FilterHome
import Stalemate.Search.Victims.DeathMetric

/-! Prices for the sixteen ordinary men and the four promotion columns.
    Ordinary tags use the file of the White-side (mirrored) origin.
    Pawn arrivals on rank zero feed a common promotion seed. Rank zero
    itself is not a permissible square of a surviving pawn. -/
namespace Chess.Post.Capture
open Ledger Cpp Kind Generator.Cpp

def seed (k : Kind) (file : Nat) (s : Sq) : Nat :=
  if s=(file,if k=pawn then 6 else 7) then 0 else
  if k=rook ∧ s=transit black (decide (file=7)) then 0 else
  if k=king ∧ (s=(6,7) ∨ s=(2,7)) then 2 else Wave.top

def plain (f : Surface) (k : Kind) (file : Nat) : Wave.Labels :=
  Wave.visit (arc f k) (seed k file)

def shared (f : Surface) (s : Sq) : Nat :=
  if s.2=0 then Wave.best (fun i => plain f pawn i s) files Wave.top else Wave.top

def promoted (f : Surface) (k : Kind) : Wave.Labels :=
  Wave.visit (arc f k) (shared f)

def rate (f : Surface) (s : Sq) (k : Kind) : Tag → Nat
  | none => if k=king ∨ k=pawn then Wave.top else promoted f k s
  | some o =>
    if k=pawn ∧ (s.2=0 ∨ o.2≠1 ∨ 8≤o.1) then Wave.top else plain f k o.1 s

def metric (f : Surface) : Metric :=
  ⟨rate f,1,2,3,fun _ => 0,true⟩

variable {f : Surface} {s t : Sq} {k : Kind} {a : Tag} {o : Sq} {file : Nat}
  {p q : Pos} {l r : Labels} {i : Cover.Input} {m : Move}

theorem ordinary (f : Surface) (k : Kind) (file : Nat) :
    Wave.Fits (arc f k) (seed k file) (plain f k file) := (Wave.visit_exact ..).1

theorem extra (f : Surface) (k : Kind) :
    Wave.Fits (arc f k) (shared f) (promoted f k) := (Wave.visit_exact ..).1

theorem bounded (f : Surface) (hs : s ∈ squares) (k : Kind) (a : Tag) :
    rate f s k a ≤ Wave.top := by
  cases a with
  | none =>
    rw [rate]
    split
    · exact Nat.le_refl _
    · exact (Nat.le_min.mp ((extra f k).seeded _ hs)).1
  | some u =>
    rw [rate]
    split
    · exact Nat.le_refl _
    · exact (Nat.le_min.mp ((ordinary f k u.1).seeded _ hs)).1

theorem price_floor (hi : High f) (hs : s ∈ squares) (file : Nat) (k : Kind) :
    floor k s ≤ plain f k file s := by
  apply (Wave.visit_exact ..).2 _ _ _ hs
  refine ⟨?_,floor_arc hi _⟩
  intro t _
  have le : floor k t ≤ Wave.top := Nat.le_trans (floor_small ..) (by decide)
  refine Nat.le_min.mpr ⟨le,?_⟩
  unfold seed
  by_cases birth : t=(file,if k=pawn then 6 else 7)
  · rw [if_pos birth,birth]
    by_cases pawnMove : k=pawn <;> simp [floor,pawnMove]
  rw [if_neg birth]
  split
  · next eq =>
    rw [eq.1,eq.2]
    cases decide (file=7) <;> decide
  split
  · next eq =>
    rw [eq.1]
    rcases eq.2 with rfl|rfl <;> decide
  · exact le

theorem shared_floor (hi : High f) (hs : s ∈ squares) : 3 ≤ shared f s := by
  unfold shared
  split
  · next last =>
    apply Wave.below (by decide)
    intro file _
    have bound := price_floor hi hs file pawn
    simpa [floor,last] using bound
  · decide

theorem promo_floor (hi : High f) (hs : s ∈ squares) (k : Kind) :
    3 ≤ rate f s k none := by
  rw [rate]
  split
  · decide
  · exact (Wave.visit_exact ..).2 (fun _ => 3)
      ⟨fun _ h => Nat.le_min.mpr ⟨by decide,shared_floor hi h⟩,
       fun _ _ _ _ => Nat.le_add_right _ _⟩ _ hs

theorem reserve (hi : High f) (hs : s ∈ squares) (lo : 2≤s.2) (up : s.2<6) :
    1 ≤ rate f s k a := by
  cases a with
  | none => exact Nat.le_trans (by decide : 1 ≤ 3) (promo_floor hi hs _)
  | some origin =>
    rw [rate]
    split
    · decide
    apply Nat.le_trans _ (price_floor hi hs _ _)
    unfold floor
    repeat' first | arith | split

theorem fares (hi : High f) (v : Cover.Valid i q) :
    Rates (metric f) i q r := by
  constructor
  · intro a live
    simp only [due,Metric.net,Metric.advance,metric]
    split
    · next cap =>
      have h := reserve (a:=man q r a) (k:=Cover.colourAt q a) hi live.1
        (v.caps a cap.1).2.1 cap.2
      arith
    · arith
  · exact fun _ _ _ => Nat.zero_le _
  · intro a live eq
    rw [eq]
    exact promo_floor hi live.1 _

theorem starts (f : Surface) (hs : s ∈ squares) (here : start.board s=some (black,k)) :
    sheet (metric f) s k s=0 := by
  have init : (squares.all fun x =>
      match start.board x with
      | some (false,z) => decide (ticket x z=some (mirrorSq x) ∧
        ¬(z=pawn ∧ (x.2=0 ∨ (mirrorSq x).2≠1 ∨ 8≤(mirrorSq x).1)) ∧
        seed z (mirrorSq x).1 x=0)
      | _ => true)=true := by decide +kernel
  have a := List.all_eq_true.mp init s hs
  rw [here] at a
  simp only [black,decide_eq_true_eq] at a
  simp only [sheet,metric,a.1,rate,if_neg a.2.1]
  have le := (ordinary f k (mirrorSq s).1).seeded _ hs
  rw [a.2.2] at le
  arith

theorem joint (f : Surface) (sh : Bool) :
    sheet (metric f) (transit black sh) rook (corner black sh) ≤
      sheet (metric f) (corner black sh) rook (corner black sh) := by
  let a := mirrorSq (corner black sh)
  have tg : ticket (corner black sh) rook=some a := by cases sh <;> rfl
  have bound := (ordinary f rook a.1).seeded (transit black sh) (by cases sh <;> decide)
  have zero : seed rook a.1 (transit black sh)=0 := by cases sh <;> rfl
  rw [zero] at bound
  simp only [sheet,metric,tg,rate,show rook ≠ pawn by decide,false_and,if_false]
  arith

#print axioms fares
#print axioms starts
#print axioms joint
end Chess.Post.Capture
