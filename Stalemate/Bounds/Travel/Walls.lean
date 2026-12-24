import Stalemate.Bounds.Travel.Exclusion
import Stalemate.Bounds.Travel.WallKeys
import Stalemate.Generation.Keys.KeyFull
namespace Chess.Routes
open Ledger Reconstruct Endpoint

variable {p q : Pos} {ms : List Move} {l out : Labels} {xs : List Nat} {bonus : Bool}
    {n : Nat} {key : List Int}

theorem final_valid (tr : Trace 5 p l ms q out) (g : Valid 5 p.board l) : Valid 5 q.board out := by
  induction tr with
  | nil => exact g
  | cons ok _ ih => exact ih (valid_step g ok)

theorem wallRate (elig : ∀ x ∈ xs, supported x) (h : wallKey xs bonus key=true) :
    Rate key (wallBarrier xs bonus) (wallFee xs) := by
  intro p q k m ms l out g ok turn tail eq
  rw [←eq] at h
  have final := final_valid tail (valid_step g ok)
  have held := heldTrace tail (valid_step g ok) (heldKey final h)
  exact wall_price elig held g ok turn

def sites (xs : List Nat) : List Sq := xs.map fun i => (i,2)
def wallTest (n : Nat) (key : List Int) (xs : List Nat) (bonus : Bool) : Bool :=
  (xs.all fun x => decide (supported x)) &&
  wallKey xs bonus key &&
  safeFee key (wallFee xs) 0 1 &&
  decide (sites xs).Nodup &&
  ((sites xs).all fun s => (Keys.fullFronts key).contains s) &&
  decide (allowance key n 0 1 0 (wallBarrier xs bonus) < 2 * ((sites xs).length : Int))

theorem wall_reject (test : wallTest n key xs bonus=true) : ¬Realizes n key := by
  simp only [wallTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at test
  obtain ⟨⟨⟨⟨⟨eligible,held⟩,fees⟩,once⟩,front⟩,gap⟩ := test
  apply reject (wallRate eligible held) fees (opening_zero (wall_opening xs bonus)) _ gap
  intro q l g h eq; subst key
  apply costs_two once
  intro t mem
  obtain ⟨inside,z,here⟩ := Keys.fullFront_enemy g h (front t mem)
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact ⟨inside,by simp [score,here,black,wallBarrier,hi]⟩

structure Entry where
  plies : Nat
  key : List Int
  files : List Nat
  bonus : Bool
  lines : List Nat

def Entry.ok (e : Entry) : Bool := wallTest e.plies e.key e.files e.bonus

def Refuted (e : Entry) : Prop :=
  ¬Realizes e.plies e.key ∧ ∀ depth ≤ e.plies, ∀ p, p=start ∨ p=darkStart →
    scan (fromFields e.key) depth p birth=false

theorem rejectEntries {es : List Entry} (all : es.all Entry.ok=true) :
    ∀ e ∈ es, Refuted e := by
  intro e mem
  have no := wall_reject (n:=e.plies) (key:=e.key) (xs:=e.files) (bonus:=e.bonus)
    (List.all_eq_true.mp all e mem)
  exact ⟨no,fun _ cap _ init => excluded_scan no init cap⟩

#print axioms rejectEntries
end Chess.Routes
