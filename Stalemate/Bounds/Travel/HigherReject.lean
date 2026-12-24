import Stalemate.Constructive.Lists
import Stalemate.Bounds.Travel.Walls
import Stalemate.Bounds.Travel.HigherWall
namespace Chess.Routes
open Ledger Reconstruct Endpoint
variable {p q : Pos} {xs : List Nat} {bonus : Bool} {n : Nat} {key : List Int}
    {v : Potential} {extra : List Sq}

theorem higherRate (elig : ∀ x ∈ xs, supported x) (h : wallKey xs bonus key=true) :
    Rate key (higherBarrier xs bonus) (wallFee xs) := by
  intro p q k m ms l out g ok turn tail eq
  rw [←eq] at h
  have final := final_valid tail (valid_step g ok)
  have held := heldTrace tail (valid_step g ok) (heldKey final h)
  exact higher_price elig held g ok turn

theorem different_prices {as bs : List Sq} (nd : (as ++ bs).Nodup)
    (two : ∀ t ∈ as, t ∈ squares ∧ 2 ≤ score v t (q.board t))
    (one : ∀ t ∈ bs, t ∈ squares ∧ 1 ≤ score v t (q.board t)) :
    2 * (as.length : Int) + bs.length ≤ bank v q.board := by
  obtain ⟨ad,bd,apart⟩ := List.pairwise_append.mp nd
  clear nd
  unfold bank total
  generalize squares = ts at *
  induction ts generalizing as bs with
  | nil =>
    have a : as=[] := by
      cases as with
      | nil => rfl
      | cons s xs => exact (List.not_mem_nil (two s (by simp)).1).elim
    have b : bs=[] := by
      cases bs with
      | nil => rfl
      | cons s xs => exact (List.not_mem_nil (one s (by simp)).1).elim
    simp [a,b]
  | cons x ts ih =>
    simp only [List.map_cons,List.sum_cons]
    have a : as.Nodup := ad
    have b : bs.Nodup := bd
    have shrink := ih (as:=as.erase x) (bs:=bs.erase x) (a.erase x) (b.erase x)
      (fun s hs t ht => apart s (List.erase_subset hs) t (List.erase_subset ht))
      (by intro t ht; have e := a.finite_mem_erase_iff.mp ht
          exact ⟨(List.mem_cons.mp (two _ e.2).1).resolve_left e.1,(two _ e.2).2⟩)
      (by intro t ht; have e := b.finite_mem_erase_iff.mp ht
          exact ⟨(List.mem_cons.mp (one _ e.2).1).resolve_left e.1,(one _ e.2).2⟩)
    by_cases hx : x ∈ as
    · have price := (two x hx).2
      have miss : x ∉ bs := fun h => apart x hx x h rfl
      rw [List.finite_length_erase_of_mem hx,List.erase_of_not_mem miss] at shrink
      omega
    · rw [List.erase_of_not_mem hx] at shrink
      by_cases hy : x ∈ bs
      · have price := (one x hy).2
        rw [List.finite_length_erase_of_mem hy] at shrink
        omega
      · have zero := pos v x (q.board x)
        rw [List.erase_of_not_mem hy] at shrink
        omega

def higherTest (n : Nat) (key : List Int) (xs : List Nat) (bonus : Bool) (extra : List Sq) : Bool :=
  (xs.all fun x => decide (supported x)) &&
  wallKey xs bonus key &&
  safeFee key (wallFee xs) 0 1 &&
  decide (sites xs ++ extra).Nodup &&
  ((sites xs ++ extra).all fun s => (Keys.fullFronts key).contains s) &&
  (extra.all fun s => decide (s.2=2 ∨ s.2=3)) &&
  decide (allowance key n 0 1 0 (higherBarrier xs bonus) <
    2 * ((sites xs).length : Int) + extra.length)

theorem higher_reject (test : higherTest n key xs bonus extra=true) : ¬Realizes n key := by
  simp only [higherTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at test
  obtain ⟨⟨⟨⟨⟨⟨eligible,held⟩,fees⟩,once⟩,front⟩,ranks⟩,gap⟩ := test
  apply reject (higherRate eligible held) fees (opening_zero (higher_opening xs bonus)) _ gap
  intro q l g h eq; subst key
  apply different_prices once
  · intro t mem
    obtain ⟨inside,z,here⟩ := Keys.fullFront_enemy g h (front t (List.mem_append_left _ mem))
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact ⟨inside,by simp [score,here,black,higher_two xs bonus z hi]⟩
  · intro t mem
    obtain ⟨inside,z,here⟩ := Keys.fullFront_enemy g h (front t (List.mem_append_right _ mem))
    refine ⟨inside,?_⟩
    rw [here]
    exact Int.ofNat_le.mpr (higher_lower xs bonus z t (ranks t mem))

structure HigherEntry where
  plies : Nat
  key : List Int
  files : List Nat
  bonus : Bool
  extra : List Sq
  lines : List Nat

def HigherEntry.ok (e : HigherEntry) : Bool := higherTest e.plies e.key e.files e.bonus e.extra

def HigherRefuted (e : HigherEntry) : Prop :=
  ¬Realizes e.plies e.key ∧ ∀ depth ≤ e.plies, ∀ p, p=start ∨ p=darkStart →
    scan (fromFields e.key) depth p birth=false

theorem rejectHigher {es : List HigherEntry} (all : es.all HigherEntry.ok=true) :
    ∀ e ∈ es, HigherRefuted e := by
  intro e mem
  have no := higher_reject (n:=e.plies) (key:=e.key) (xs:=e.files) (bonus:=e.bonus)
    (extra:=e.extra) (List.all_eq_true.mp all e mem)
  exact ⟨no,fun _ cap _ init => excluded_scan no init cap⟩

#print axioms rejectHigher
end Chess.Routes
