import Stalemate.Bounds.Travel.Prices
import Stalemate.Generation.Keys.KeyPins
namespace Chess.Routes
open Ledger Reconstruct

abbrev FullCard := Priced Keys.Full.Job

def fullGoals (x : FullCard) : Bool :=
  Keys.Full.validPlan x.key x.jobs &&
  dominates x.v.value (Keys.Full.reward x.key x.jobs)

def fullPricing (x : FullCard) : Bool :=
  basics x (Keys.Full.demand x.jobs) && check x.v.value (feeTable x.f) && fullGoals x

theorem full_reject {x : FullCard} (test : fullPricing x=true) : x.refuted := by
  simp only [fullPricing,basics,fullGoals,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨fee,first⟩,gap⟩,edges⟩,valid,value⟩ := test
  apply finish fee edges first _ gap
  intro q l g h eq
  rw [←eq] at valid value
  exact Int.le_trans (Keys.Full.demand_bound g h valid) (more value q)

#print axioms full_reject
end Chess.Routes
