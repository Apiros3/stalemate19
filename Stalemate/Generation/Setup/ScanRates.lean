import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Scan.ScanVector
import Stalemate.Generation.Setup.SetupRates
/-! Static travel prices for the concrete archive loader. Well-formed
target codes follow from the printed signature and are preserved in
every variant, including the queen retry. -/
namespace Chess.Generator.Scan
open Chess.Cpp Chess.Cpp.Survivor Ledger Kind Reconstruct BitSearch.Correct BitSearch.Fast
variable {q : Pos} {l : Labels} {n : Nat} {cs : Option Bool} {row x : Raw}
    {st : GState} {sub : List Sq} {g : BitSearch.Geo}

def targetCodes (row : Raw) :=
  origins.all fun o =>
    let v := getF row (index o)
    decide (v<320 ∧ (64≤v → o.2=1))

theorem codes_ok (p : Potential) (row : Raw) :
    Load.codes (vector row p) = targetCodes row := by
  apply Bool.eq_iff_iff.mpr
  simp only [Load.codes,targetCodes,List.all_eq_true,decide_eq_true_eq]
  apply forall_congr'
  intro o
  apply forall_congr'
  intro mem
  rw [target _ _ _ (code_bounds mem).2.2]

theorem printed_codes (pr : Printed n st sub cs q l row) : targetCodes row=true := by
  apply List.all_eq_true.mpr
  intro i hi
  simp only [getF,raw_field pr.ids hi,Option.getD_some,field_find,decide_eq_true_eq]
  cases e : findWhite q l i with
  | none => simp
  | some pair =>
    obtain ⟨s,z⟩ := pair
    have on := square_lt (findWhite_info e).1
    unfold index at on
    change Reconstruct.encode i s z<320 ∧ (64≤Reconstruct.encode i s z → i.2=1)
    unfold Reconstruct.encode
    dsimp only
    split
    · split <;> (try split) <;> arith
    · arith

theorem variant_codes (valid : targetCodes row=true)
    (mem : x∈alternatives row) : targetCodes x=true := by
  unfold alternatives at mem
  split at mem
  · obtain rfl := List.mem_singleton.mp mem
    exact valid
  · next j eq =>
    rcases List.mem_cons.mp mem with same|rest
    · rw [same]; exact valid
    obtain rfl := List.mem_singleton.mp rest
    have tag := List.find?_some eq
    simp only [decide_eq_true_eq] at tag
    apply List.all_eq_true.mpr
    intro i hi
    have old := List.all_eq_true.mp valid i hi
    dsimp only at old ⊢
    rw [getF,Array.set!,Array.getElem?_setIfInBounds]
    by_cases same : j=index i
    · have data := List.mem_of_find?_eq_some eq
      obtain ⟨u,hu,id⟩ := List.mem_map.mp data
      have file := code_bounds hi
      have pawn : i.2=1 := by
        unfold index at same
        arith
      have inRow : j<row.size := by
        apply Decidable.byContradiction; intro bad
        rw [Array.getElem?_eq_none (by arith)] at tag
        contradiction
      rw [Array.getElem?_eq_getElem inRow] at tag
      simp only [Option.getD_some] at tag
      rw [if_pos same]
      simp [inRow,pawn,getElem!_pos row j inRow]
      arith
    · rw [if_neg same]; exact old

theorem config_rates (shared : Load.boardPrices g=true) (good : targetCodes row=true)
    (p : Potential) :
    Rates (config g row p) (fromInput row p).tg := by
  apply Load.setup_rates shared (by rwa [codes_ok])
  intro o ho
  rw [target _ _ _ (code_bounds ho).2.2]
  rfl

theorem variant_rates (shared : Load.boardPrices g=true)
    (pr : Printed n st sub cs q l row) (mem : x∈alternatives row) (p : Potential) :
    Rates (config g x p) (fromInput x p).tg :=
  config_rates shared (variant_codes (printed_codes pr) mem) p

#print axioms variant_rates
end Chess.Generator.Scan
