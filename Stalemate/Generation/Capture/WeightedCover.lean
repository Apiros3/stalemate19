import Stalemate.Generation.Capture.WeightedPrune
import Stalemate.Generation.Capture.CapCache

namespace Chess.Post.Check
open Ledger Kind Cpp Generator.Cpp Reconstruct
open scoped Chess.Generator.Scan.Geo Chess.Generator.Scan

def fourTests (row : Raw) (st : GState) (d : Nat) : Bool :=
  let paid := decide (0<st.d)
  let strong := Tables.metric true row
  let spare := getF row 17 - getF row 22
  pruned row strong paid (levy true st d ((st.w:Int) - getF row 22)) &&
  pruned row strong paid (levy true st d spare) &&
  pruned row (Tables.metric false row) paid (levy false st d spare) &&
  pruned row (Capture.fastMetric (Capture.plan row)) paid
    (2*(9-st.losses) + getF row 17 - Capture.base row - st.d)

theorem fourTests_ok {row : Raw} {st : GState} {n : Nat} {sub : List Sq}
    {q : Pos} {l : Labels} {cs : Option Bool}
    (h : ThroughPlans q l cs st sub) (pr : Printed n st sub cs q l row)
    (test : FourTests (Tables.metric true row) (Tables.metric false row) (Capture.concrete row)
      q l cs st sub row) :
    fourTests row st (Generator.drops true (signature q l))=true := by
  obtain ⟨first,second,third,fourth⟩ := test
  rw [←Match.input_eq pr h] at first second third fourth
  simp only [fourTests,Capture.fastMetric_eq,(Capture.selected h pr).2,Bool.and_eq_true]
  exact ⟨⟨⟨pruned_ok first,pruned_ok second⟩,pruned_ok third⟩,pruned_ok fourth⟩

#print axioms fourTests_ok
end Chess.Post.Check
