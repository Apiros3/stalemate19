import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Placement.PinSum
namespace Chess.Generator.Cpp
open Ledger Endpoint Kind Reconstruct
noncomputable section

variable {p q : Pos} {l : Labels} {cs : Option Bool} {s : State}
    {a t u : Sq} {sub : List Sq} {ms : List Move}

def surplus (q : Pos) (l : Labels) (cs : Option Bool) : Int :=
  mass 5 .labor q.board l - Keys.spend (signature q l) cs

theorem fullBudget (tr : Trace 5 p birth ms q l) (first : p=start ∨ p=darkStart)
    (g : Valid 5 q.board l) (length : ms.length ≤ 18) :
    (drops true (signature q l) : Int) + total (defender q true) ≤ 9 := by
  have lim := bound tr first
  have small : sum q.board l ≤ 9 := by arith
  apply Int.le_trans _ small
  apply Int.le_trans (Int.add_le_add (pawn_budget g) (Int.le_refl _))
  rw [add_total]
  apply mono_total
  intro t _
  cases eq : q.board t with
  | none => simp [val,pawnValue,defender,eq]
  | some man =>
    obtain ⟨c,k⟩ := man
    cases c <;> cases k <;> simp [val,pawnValue,defender,rate,eq]

theorem moreArrivals (m : Placement q) (g : Valid 5 q.board l) :
    total (offerAt m l) + total (defender q false) ≤ PinCost.mass 5 .arrivals q.board l := by
  rw [add_total]
  apply mono_total
  intro t _
  by_cases placed : m.occ t
  · obtain ⟨z,here⟩ := m.partialOcc _ placed
    have price := gift_cost g (by decide) here (fun _ _ => Nat.min_le_left _ _)
    simp [offerAt,placed,defender,here,PinCost.value,white,price]
  · simp only [offerAt,if_neg placed,Int.zero_add]
    cases e : q.board t with
    | none => simp [PinCost.value,defender,e]
    | some man =>
      obtain ⟨c,z⟩ := man
      cases c <;> simp [PinCost.value,defender,rate,e]

theorem added (q : Pos) (l : Labels) :
    PinCost.mass 5 .combined q.board l =
      mass 5 .labor q.board l + PinCost.mass 5 .arrivals q.board l +
      mass 5 .losses q.board l := by
  have eq (mode : Mode) : mass 5 mode q.board l =
      total (fun s => value 5 mode s (q.board s) (l s)) := rfl
  have eq' (mode : Mode) : PinCost.mass 5 mode q.board l =
      total (fun s => PinCost.value 5 mode s (q.board s) (l s)) := rfl
  simp only [eq,eq',add_total]
  congr 1; funext t
  cases q.board t with
  | none => simp [value,PinCost.value]
  | some a =>
    obtain ⟨c,k⟩ := a
    cases c <;> simp [value,PinCost.value] <;> arith

theorem ThroughPlans.loss (h : ThroughPlans q l cs s sub) :
    s.losses = 16 - count (Friendly q) := by
  obtain ⟨n,f⟩ := h.ready.witness
  have eq : count n.view.occ = count (Friendly q) := by
    apply Int.le_antisymm
    · exact count_mono (fun t _ a => n.view.partialOcc t a)
    · apply count_mono
      intro t ht own
      rw [←f.occ]; exact h.ready.all t ht own
  have books := f.faithful.books
  simp only [State.losses,State.a,f.act,f.miss]; arith

theorem ThroughPlans.extended (h : ThroughPlans q l cs s sub)
    (tr : Trace 5 p birth ms q l) (first : p=start ∨ p=darkStart)
    (length : ms.length ≤ 18) :
    (s.d:Int) + total (defender q false) + max 0 (s.losses - s.w + surplus q l cs) ≤ 9 := by
  obtain ⟨n,f⟩ := h.ready.witness
  have gifts := moreArrivals n.view h.actual.ok.valid
  rw [f.faithful.gifts,←f.gifts] at gifts
  have short := PinCost.clean tr first h.actual.mate.whiteTurn .arrivals
  have both := PinCost.clean tr first h.actual.mate.whiteTurn .combined
  rw [added,loss_sum] at both
  simp only [initial,budget] at both short
  have lossCount := h.loss
  have spare := h.white
  unfold surplus
  arith

theorem pinsNonneg (full : Bool) (k : Sq) (caps need : Mask) [DecidablePred caps] [DecidablePred need] :
    0 ≤ pinDemand full k caps need := by
  unfold pinDemand
  generalize (squares.filter fun t => decide (need t)) = xs
  induction xs with
  | nil => exact Int.le_refl _
  | cons t xs ih =>
    have a : 0≤pinBill full k caps t := by
      unfold pinBill flag; repeat' first | arith | split
    simp only [List.map_cons,List.sum_cons]; arith

/-- The return tests in plans() through the numeric test following
    survives(), before the call to cover(). -/
structure PlanGuards (q : Pos) (l : Labels) (s : State) (sub : List Sq) (used : Nat) : Prop where
  initial : cap (block s sub) + s.d + max 0 (s.losses-s.w) ≤ 9
  price : cap (block s sub) + drops true (signature q l) + surcharge (block s sub) ≤ 9
  hide : ∀ u, Hidden (q.royal white) (requested s sub) u → ¬block s sub u
  total : bill true (q.royal white) (block s sub) (requested s sub) + drops true (signature q l) ≤ 9
  home : bill false (q.royal white) (block s sub) (requested s sub) + s.d +
    max 0 (s.losses-s.w) ≤ 9
  spare : used ≤ s.w
  usedBudget : bill false (q.royal white) (block s sub) (requested s sub) + s.d +
    max 0 (s.losses-s.w+used) ≤ 9

theorem ThroughPlans.numeric (h : ThroughPlans q l cs s sub) (tr : Trace 5 p birth ms q l)
    (first : p=start ∨ p=darkStart) (length : ms.length ≤ 18)
    {used : Nat} (cost : (used:Int) ≤ surplus q l cs) : PlanGuards q l s sub used := by
  let k := q.royal Chess.white
  have full := h.funded true
  have paid := h.funded false
  have sum := fullBudget tr first h.actual.ok.valid length
  have more := h.extended tr first length
  have off := pinsNonneg false k (block s sub) (requested s sub)
  have price := pinsNonneg true k (block s sub) (requested s sub)
  have time := h.white
  have lab := h.actual.ok.limit .labor
  simp only [budget,saving,initial] at lab
  simp only [bill,if_true,Bool.false_eq_true,if_false,Int.add_zero] at full paid
  unfold surplus at cost more
  refine ⟨?_,?_,h.clear,?_,?_,?_,?_⟩ <;>
    simp only [bill,k,if_true,Bool.false_eq_true,if_false,Int.add_zero] at * <;> arith

theorem ThroughPlans.beforeSurvives (h : ThroughPlans q l cs s sub) (tr : Trace 5 p birth ms q l)
    (first : p=start ∨ p=darkStart) (length : ms.length ≤ 18) : PlanGuards q l s sub 0 := by
  have paid := Keys.spend_le h.actual.ok.valid h.share
  exact h.numeric tr first length (by unfold surplus; arith)

theorem ThroughPlans.shifted (h : ThroughPlans q l cs s sub)
    (tr : Trace 5 p birth ms q l) (first : p=start ∨ p=darkStart) (len : 2 ≤ ms.length)
    {N : Nat} (length : ms.length ≤ N) (cut : N=17 ∨ N=18)
    {used : Nat} (cost : (used:Int) ≤ surplus q l cs) :
    (used:Int) ≤ (s.w:Int)-(18-(N:Int)) := by
  have labor := (normalized tr first len h.actual.mate.whiteTurn (by decide)).limit .labor
  simp only [initial,budget,saving] at labor
  have time := h.white
  unfold surplus at cost; arith

#print axioms ThroughPlans.beforeSurvives
#print axioms ThroughPlans.numeric
#print axioms ThroughPlans.shifted
end
end Chess.Generator.Cpp
