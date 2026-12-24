import Stalemate.Search.Reference.SearchStages
import Stalemate.Search.Captures.PeelUsed
import Stalemate.Generation.Cover.CoverTable
namespace Chess.Cpp
open Ledger Generator.Cpp Reconstruct

/-- Output of the verified part of generation. No archive is consulted. -/
structure Generated (n : Nat) (q : Pos) (l : Labels) (cs : Option Bool)
    (st : GState) (sub : List Sq) : Prop where
  through : ThroughPlans q l cs st sub
  before : PlanGuards q l st sub 0
  cover : Cover.run (Cover.input (q.royal white) st sub)
    (9-(Generator.drops true (signature q l):Int))
  scan : ∀ d, PeelInput d cs q l →
    ∃ b, Deaths.Accepted d (actual q l) q l b ∧
      ∀ used : Nat, used ≤ b →
        (used:Int) ≤ surplus q l cs ∧ PlanGuards q l st sub used ∧
        (used:Int) ≤ (st.w:Int)-(18-(n:Int))

variable {q : Pos} {l : Labels} {cs : Option Bool} {ms : List Move}
    {n : Nat} {st : GState} {sub : List Sq} {row : Raw}

theorem generated (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (playOk : play (startAt n) ms=some q)
    (len : 2 ≤ ms.length) (limit : ms.length ≤ n)
    (turn : q.turn=white) (mate : stale q=true) :
    ∃ st sub, Generated n q l cs st sub := by
  have first : startAt n=start ∨ startAt n=darkStart := by
    rcases size with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  have top : ms.length ≤ 18 := by omega
  obtain ⟨s,sub,h⟩ := throughPlansTagged pl first len top playOk turn mate
  refine ⟨s,sub,h,h.beforeSurvives pl.trace first top,Cover.fromPlansFast h pl.trace first top,?_⟩
  rintro d ⟨rfl,geom,caseOK⟩
  have tg : Agrees (actual q l) q l := fun _ _ => rfl
  have kept : AllNamed (actual q l) q l := by
    intro x hx z here
    rw [tg.loc h.actual.ok.valid hx here]; simp
  obtain ⟨b,pass,fee⟩ := Deaths.accepted_actual (c:=startSide n) pl tg.ends kept
    turn (by omega) geom caseOK
  refine ⟨b,pass,?_⟩
  intro used less
  have cost : (used:Int) ≤ surplus q l d.mode := by unfold surplus; omega
  exact ⟨cost,h.numeric pl.trace first top cost,h.shifted pl.trace first len limit size cost⟩

/-- The serialized fields required from the remaining filters. The last
    column is only required to be no greater than the first success of
    the survivor scan on the indicated choice of stationary home men. -/
structure Retained (n : Nat) (st : GState) (sub : List Sq) (cs : Option Bool)
    (q : Pos) (l : Labels) (row : Raw) : Prop where
  size : row.size=23
  ids : row.toList.take 16=origins.map st.output
  mode : modeOf row=cs
  pin : MaskFor (pinList row) (requested st sub)
  blocks : MaskFor (blockList row) (block st sub)
  spare : getF row 17=(st.w:Int)-(18-(n:Int))
  used : ∃ d b, PeelInput d cs q l ∧ getF row 22=(b:Nat) ∧
    ∀ t, Deaths.Accepted d (actual q l) q l t → b ≤ t

theorem Generated.printed (gen : Generated n q l cs st sub)
    (kept : Retained n st sub cs q l row) : Printed n st sub cs q l row := by
  refine ⟨kept.size,?_,kept.mode,kept.pin,kept.blocks,kept.spare,?_⟩
  · rw [kept.ids,gen.through.fields]; rfl
  · obtain ⟨d,b,rule,used,small⟩ := kept.used
    obtain ⟨t,yes,budget⟩ := gen.scan d rule
    have cost := (budget b (small t yes)).1
    rw [used]; unfold surplus at cost; omega

/-- The three independent obligations that remain for the concrete files.
    The first concerns post-generation pruning and serialization, the
    second the pricing data, the third the negative search executions. -/
def Covered (n : Nat) (rows : List Raw) :=
  ∀ q l cs st sub, Generated n q l cs st sub →
    ∃ row ∈ rows, Retained n st sub cs q l row

def Certified (n : Nat) (rows : List Raw) (pot : Raw → Potential) :=
  ∀ q l cs st sub, Generated n q l cs st sub →
    ∀ row ∈ rows, Retained n st sub cs q l row → Tables pot n q l row

def negative (n : Nat) (rows : List Raw) (pot : Raw → Potential) (hash : Node → Nat) :=
  rows.all fun row => !(MemoDFS.restart pot hash 15 1500000 row n).found

structure Checked (n : Nat) (rows : List Raw) (pot : Raw → Potential) (hash : Node → Nat) : Prop where
  coverage : Covered n rows
  prices : Certified n rows pot
  results : negative n rows pot hash=true

theorem Checked.excludes {rows : List Raw} {pot : Raw → Potential} {hash : Node → Nat}
    (h : Checked n rows pot hash) (size : n=17 ∨ n=18) {k : Nat} (lo : 2 ≤ k)
    (hi : k ≤ n) : ¬whiteStuck (startAt n) k := by
  rintro ⟨ms,q,rfl,playOk,turn,mate⟩
  obtain ⟨out,tr⟩ := trace_of_play 5 birth playOk
  obtain ⟨mode,pl⟩ := plans_of_trace tr
  obtain ⟨s,sub,gen⟩ := generated size pl playOk lo hi turn mate
  obtain ⟨x,mem,ret⟩ := h.coverage _ _ _ _ _ gen
  have data := h.prices _ _ _ _ _ gen x mem ret
  have hit := printed_complete size pl lo hi gen.through (gen.printed ret) data hash
  have no := List.all_eq_true.mp h.results x mem
  simp [hit] at no

/-- Conditional on both Checked inputs. No proof of either input is
    obtained by importing a file or trusting the output of a C++ process. -/
theorem minimum_of_checked {odd even : List Raw} {u v : Raw → Potential}
    {a b : Node → Nat} (oddOK : Checked 17 odd u a) (evenOK : Checked 18 even v b) :
    LeastStalemate 19 := by
  apply window_normalized.mpr
  exact ⟨oddOK.excludes (.inl rfl) (k:=15) (by decide) (by decide),
    evenOK.excludes (.inr rfl) (k:=16) (by decide) (by decide),
    oddOK.excludes (.inl rfl) (k:=17) (by decide) (by decide),
    evenOK.excludes (.inr rfl) (k:=18) (by decide) (by decide)⟩

#print axioms generated
#print axioms minimum_of_checked
end Chess.Cpp
