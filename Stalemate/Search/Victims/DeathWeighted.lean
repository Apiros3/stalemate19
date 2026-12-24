import Stalemate.Search.Victims.DeathWall
import Stalemate.Search.Victims.DeathMetric

/-! The weighted cover budget. Individual Black prices
    may depend on origin, destination, and promotion choice. -/
namespace Chess.Cpp.Victim
open Ledger Deaths Survivor Reconstruct Generator.Cpp Endpoint Kind
noncomputable section
attribute [local irreducible] levels prices

variable {cs : Option Bool} {q : Pos} {l : Labels} {ms : List Move}
    {n : Nat} {st : GState} {sub : List Sq} {row : Raw}
    {f : Surface} {price : Metric}

theorem zero_zone {s : Sq} {k : Kind} (hit : start.board s=some (black,k)) :
    zone 5 s=0 := by
  rcases s with ⟨x,y⟩
  unfold zone
  split
  · next h =>
    have small : y=2 ∨ y=3 ∨ y=4 ∨ y=5 := by dsimp only at h; omega
    rcases small with rfl|rfl|rfl|rfl <;> simp [start] at hit
  · rfl

theorem zero_stock (tr : Triangle f price) :
    stock (holdings price) start.board birth=0 := by
  change total (fun s => unit (holdings price) s (start.board s) (birth s))=0
  have all : ∀ s ∈ squares, unit (holdings price) s (start.board s) (birth s)=0 := by
    intro s hs
    cases hit : start.board s with
    | none => rfl
    | some u =>
      rcases u with ⟨c,k⟩
      cases c with
      | true => rfl
      | false =>
        simp [unit,holdings,black,birth,tr.start s hs k hit,zero_zone hit]
  change (squares.map (fun s => unit (holdings price) s (start.board s) (birth s))).sum=0
  rw [List.map_congr_left (g:=fun _ => (0:Int)) all]
  exact (show ((squares.map fun _ => (0:Int)).sum)=0 by decide +kernel)

theorem fund (price : Metric) (m : Placement q) (g : Valid 5 q.board l) :
    Cover.sumAt (fun a => a ∈ squares ∧ Enemy q a)
      (fun a => (price a (Cover.colourAt q a) (l a).origin : Int)) +
      total (offerAt m l) ≤ stock (holdings price) q.board l := by
  unfold Cover.sumAt
  rw [add_total]
  apply mono_total
  intro t ht
  by_cases placed : m.occ t
  · obtain ⟨z,here⟩ := m.partialOcc _ placed
    have cost := gift_cost g (by decide) here (fun _ _ => Nat.min_le_left _ _)
    simp [offerAt,placed,Enemy,here,unit,holdings,black,white,cost]
  · simp only [offerAt,if_neg placed,Int.add_zero]
    cases e : q.board t with
    | none => simp [Enemy,e,unit]
    | some man =>
      obtain ⟨c,z⟩ := man
      cases c <;> simp [Enemy,ht,e,Cover.colourAt,unit,holdings,black] <;> omega

theorem weighted (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2 ≤ ms.length)
    (limit : ms.length ≤ n) (h : ThroughPlans q l cs st sub) (pr : Printed n st sub cs q l row)
    (tr : Triangle (surface cs q l (getF row 17)) price) :
    Cover.sumAt (fun a => a ∈ squares ∧ Enemy q a)
      (fun a => (price a (Cover.colourAt q a) (l a).origin : Int)) +
      st.d ≤ 2*(9-st.losses) + getF row 17 - (result cs q l (getF row 17)).base := by
  have bound := balance_trace (p:=startAt n) tr (fun _ high => result_pos high) (initial_valid 5) pl.trace
    h.actual.mate.whiteTurn (corridor_ok size pl len limit h pr)
  obtain ⟨node,witness⟩ := h.ready.witness
  have endCost := fund price node.view h.actual.ok.valid
  rw [witness.faithful.gifts,←witness.gifts] at endCost
  have begin : balanceAt price (startAt n) birth = -32 := by
    change stock (holdings price) start.board birth + mass 5 .labor start.board birth +
      2 * mass 5 .losses start.board birth = _
    rw [zero_stock tr,initial_mass 5 (by decide),initial_mass 5 (by decide)]
    rfl
  rw [begin,balanceAt,loss_sum] at bound
  have miss := h.loss
  have paid := (result_ok size pl len limit h pr (fun _ => false)).2.1
  unfold surplus at paid
  have spare := pr.spare
  have whiteTime := h.white
  omega

#print axioms weighted
end
end Chess.Cpp.Victim
