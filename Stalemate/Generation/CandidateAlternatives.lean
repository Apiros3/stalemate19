import Stalemate.Generation.Pawns.OfficerMask
import Stalemate.Bounds.Travel.Reduction

/-!
Isolate the remaining obligation for the original files. The check is
valid for arbitrary inputs. No lookup table or generator output is
assumed complete. Index certificates can discharge either side.
-/
namespace Chess.Generator
open Ledger Reconstruct Routes

def outside (all saved : List (List Int)) :=
  all.filter fun key => !(saved.contains key)

def pass (certs : List Index) (odd even : List (List Int)) :=
  replayed ((pending certs 17 odd).map fromFields)
           ((pending certs 18 even).map fromFields)

theorem split {p : Pos} {n : Nat} (all saved : List (List Int))
    (fromFile : ruledOut (saved.map fromFields) p n = true)
    (other : ruledOut ((outside all saved).map fromFields) p n = true) :
    ruledOut (all.map fromFields) p n = true := by
  simp only [ruledOut,List.all_map,List.all_eq_true,Function.comp_apply] at *
  intro key mem
  by_cases here : key ∈ saved
  · exact fromFile _ here
  · exact other _ (List.mem_filter.mpr ⟨mem,by simp [here]⟩)

theorem split_search (odd even savedOdd savedEven : List (List Int))
    (fromFile : replayed (savedOdd.map fromFields) (savedEven.map fromFields) = true)
    (other : replayed ((outside odd savedOdd).map fromFields)
                      ((outside even savedEven).map fromFields) = true) :
    replayed (odd.map fromFields) (even.map fromFields) = true := by
  simp only [replayed,Bool.and_eq_true] at *
  exact ⟨⟨⟨split _ _ fromFile.1.1.1 other.1.1.1,split _ _ fromFile.1.1.2 other.1.1.2⟩,
    split _ _ fromFile.1.2 other.1.2⟩,split _ _ fromFile.2 other.2⟩

theorem pass_iff {certs : List Index} (proof : Proved certs) (odd even : List (List Int)) :
    replayed (odd.map fromFields) (even.map fromFields) = true ↔
    pass certs odd even = true := by
  simp only [pass,replayed,Bool.and_eq_true]
  rw [trim_at proof (by decide : 15≤17) (.inr rfl) odd,
      trim_at proof (by decide : 16≤18) (.inl rfl) even,
      trim_at proof (by decide : 17≤17) (.inr rfl) odd,
      trim_at proof (by decide : 18≤18) (.inl rfl) even]

theorem remaining {certs : List Index} (proof : Proved certs)
    (savedOdd savedEven : List (List Int)) :
    LeastStalemate 19 ↔ pass certs savedOdd savedEven = true ∧
    pass certs (outside (candidates 8) savedOdd) (outside (candidates 9) savedEven) = true := by
  rw [←pass_iff proof,←pass_iff proof]
  constructor
  · intro result
    exact ⟨((file_criterion _ _).mp result).2,((file_criterion _ _).mp result).2⟩
  · rintro ⟨archive,extra⟩
    exact criterion.mpr (split_search _ _ _ _ archive extra)

#check remaining
#print axioms remaining
end Chess.Generator
