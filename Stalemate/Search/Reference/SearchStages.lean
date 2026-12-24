import Stalemate.Search.Reference.SearchRows
import Stalemate.Search.Reference.SearchPriceCheck
import Stalemate.Generation.Placement.PlanGuards
import Stalemate.Search.Captures.PeelRun
import Stalemate.Search.Memo.MemoPacked

/-! Certain generator cuts after reaching plans() and before the archive.
    The budget passed to trySet is increased from zero until a success.
    The branch proved here uses the genuine choice of stationary men. -/
namespace Chess.Cpp
open Ledger Generator.Cpp
variable {q : Pos} {l : Labels} {cs : Option Bool} {ms : List Move}
    {n : Nat} {st : GState} {sub : List Sq} {row : Raw}

def PeelInput (d : Deaths.Table) (cs : Option Bool) (q : Pos) (l : Labels) :=
  d.mode=cs ∧ Deaths.Geometry d ∧
  Deaths.HomeRule d (actual q l) (Deaths.actualExtra cs (actual q l) l)

def Feasible (n : Nat) (q : Pos) (l : Labels) (cs : Option Bool)
    (st : GState) (sub : List Sq) : Prop :=
  PlanGuards q l st sub 0 ∧
  ∀ d, PeelInput d cs q l →
    ∃ b, Deaths.Passes d (actual q l) q l b ∧
      ∀ used : Nat, used ≤ b →
        (used:Int) ≤ surplus q l cs ∧ PlanGuards q l st sub used ∧
        (used:Int) ≤ (st.w:Int)-(18-(n:Int))

theorem before_filters (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2 ≤ ms.length) (limit : ms.length ≤ n)
    (h : ThroughPlans q l cs st sub) : Feasible n q l cs st sub := by
  have first : startAt n=start ∨ startAt n=darkStart := by
    rcases size with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  have top : ms.length ≤ 18 := by omega
  refine ⟨h.beforeSurvives pl.trace first top,?_⟩
  rintro d ⟨rfl,geom,caseOK⟩
  have tg : Agrees (actual q l) q l := fun _ _ => rfl
  have kept : AllNamed (actual q l) q l := by
    intro x hx z here
    rw [tg.loc h.actual.ok.valid hx here]
    simp
  have chosen := Deaths.chosen_home (c:=startSide n) pl tg.ends geom caseOK
  obtain ⟨b,pass,fee⟩ := Deaths.passes_actual (c:=startSide n) pl tg.ends kept
    h.actual.mate.whiteTurn (by omega) geom chosen
  refine ⟨b,pass,?_⟩
  intro used less
  have cost : (used:Int) ≤ surplus q l d.mode := by unfold surplus; omega
  exact ⟨cost,h.numeric pl.trace first top cost,h.shifted pl.trace first len limit size cost⟩

theorem trySet_of_pass {d : Deaths.Table} {tg : Targets} {b : Nat}
    (pass : Deaths.Passes d tg q l b) :
    ∃ extra left, Deaths.survivorBill d extra tg + left ≤
        Keys.spend (Reconstruct.signature q l) d.mode + b ∧
      ∀ r order fuel, Deaths.CaseMask d tg r q l →
        r.allowance=Deaths.allowance d extra tg left →
        (∀ s z, Deaths.Held r q s z → s ∈ order) →
        Deaths.size r < fuel → Deaths.trySet d q l order fuel r=true := by
  obtain ⟨extra,left,affordable,proof⟩ := pass
  exact ⟨extra,left,affordable,fun _ _ _ kin price complete enough =>
    Deaths.trySet_success proof kin price complete enough⟩

#print axioms before_filters
#print axioms trySet_of_pass
end Chess.Cpp
