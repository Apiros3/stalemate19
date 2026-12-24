import Stalemate.Generation.Filters.PostBills
import Stalemate.Generation.Filters.PostGuard
/-! The residual generation obligations. Static home rates, matching
    geometry, candidate flags and Black move budget are already discharged. -/
namespace Chess.Post
open Ledger Kind Cpp Cpp.Survivor Endpoint Generator.Cpp Reconstruct
noncomputable section
variable {q : Pos} {l r : Labels} {row : Raw} {n : Nat} {cs : Option Bool}
  {st : GState} {sub : List Sq} {ms : List Move}

namespace Match

structure Schedule (row : Raw) (q : Pos) (r : Labels) (w z : Nat)
    (bills : Sq → Option Sq) : Prop where
  valid : eligible row q r bills
  disjoint : ∀ x, alive q x → ∀ y, alive q y → x≠y → ∀ i, bills x=some i → bills y≠some i
  victims : total (issued row q r bills) Pay.cost ≤ w
  quiet : total (issued row q r bills) Pay.quietCost ≤ z
  both : total (issued row q r bills) Pay.cost +
    total (issued row q r bills) Pay.quietCost + (getF row 20).toNat ≤ z+w
  first : total (issued row q r bills) Pay.quietCost < z ∨
    ∃ t, alive q t ∧ (issue row q r bills t).opens=true

theorem receipts {bills : Sq → Option Sq} {w z : Nat} (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (lim : ms.length≤n)
    (people : Persons q l r) (v : Ledger.Valid 5 q.board l) (s : Schedule row q r w z bills) :
    Receipts (actualTable row) q r w z (leftBlack q l) (issued row q r bills) := by
  refine ⟨?_,?_,separate s.disjoint,s.victims,s.quiet,black_budget size pl lim people v,s.both,?_⟩
  · intro x hx
    obtain ⟨t,live,rfl⟩ := member hx
    exact bill people s.valid live
  · intro t live
    exact ⟨_,List.mem_map.mpr ⟨_,on_board.mpr live,rfl⟩,rfl⟩
  · right
    rcases s.first with spare|⟨t,live,op⟩
    · exact .inl spare
    exact .inr ⟨_,List.mem_map.mpr ⟨_,on_board.mpr live,rfl⟩,op⟩

end Match

def engine (c : Raw → Metric) (row : Raw) : Filters :=
  ⟨Tables.metric true row,Tables.metric false row,c row,Match.actualTable row⟩

variable {c : Raw → Metric} {rows : List Raw}

structure Remaining (n : Nat) (c : Raw → Metric) : Prop where
  capture : ∀ q l cs st sub ms, Plans cs (startAt n) birth ms q l →
    2≤ms.length → ms.length≤n → ReadyRow n (cppPaths.paths cs (actual q l)) q l cs st sub →
    let x := recordRow n q l cs st sub
    Guard.Capture (c x) cs q l (atEnd q st sub) x
  payments : ∀ q l cs st sub ms, Plans cs (startAt n) birth ms q l →
    2≤ms.length → ms.length≤n → ReadyRow n (cppPaths.paths cs (actual q l)) q l cs st sub →
    let x := recordRow n q l cs st sub
    ∀ r, Persons q l r → ∃ m, Match.Schedule x q r (freeWhite x).toNat (leftQuiet st) m

theorem details (size : n=17 ∨ n=18) (h : Remaining n c)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2≤ms.length) (lim : ms.length≤n)
    (ready : ReadyRow n (cppPaths.paths cs (actual q l)) q l cs st sub) :
    let x := recordRow n q l cs st sub
    Guard.Local (engine c x) q l cs st sub x := by
  have v := ready.gen.through
  have g := Match.geometry ready.spec v (Match.admitted (recordRow n q l cs st sub))
  have cv := Cover.atCall v
  refine ⟨Tables.static true ready.spec cv,Tables.static false ready.spec cv,
    h.capture _ _ _ _ _ _ pl len lim ready,
    Match.input_eq ready.spec v,Match.forbidden_eq ready.spec v.actual.ok.valid,g.layout,g.once,
    Match.drops_eq n cs q l st sub,?_⟩
  intro x persons
  obtain ⟨m,grant⟩ := h.payments _ _ _ _ _ _ pl len lim ready x persons
  exact ⟨_,Match.receipts size pl lim persons v.actual.ok.valid grant⟩

def Saved (n : Nat) (rows : List Raw) (c : Raw → Metric) :=
  ∀ q l cs st sub, InitialGuards (cppPaths.empty cs) q l →
    ReadyRow n (cppPaths.paths cs (actual q l)) q l cs st sub →
    let x := recordRow n q l cs st sub
    Accepted (engine c x) q l cs st sub x → x∈rows

theorem pipeline (size : n=17 ∨ n=18) (h : Remaining n c) (saved : Saved n rows c) :
    Guard.Pipeline n rows (engine c) :=
  ⟨fun _ _ _ _ _ _ pl len lim _ ready => details size h pl len lim ready,saved⟩

def Configured {n : Nat} (b : Verification.Batch n) :=
  ∃ c, b.engine=engine c ∧ Remaining n c ∧ Saved n b.rows c

theorem coverage {b : Verification.Batch n} (size : n=17 ∨ n=18) (h : Configured b) :
    Guard.Pipeline n b.rows b.engine := by
  obtain ⟨c,eq,ready,saved⟩ := h
  rw [eq]
  exact pipeline size ready saved

theorem minimum_configured (odd : Verification.Batch 17) (even : Verification.Batch 18)
    (left : Configured odd) (right : Configured even)
    (oddOK : odd.check=true) (evenOK : even.check=true) :
    LeastStalemate 19 :=
  Guard.minimum odd even (coverage (.inl rfl) left) (coverage (.inr rfl) right) oddOK evenOK

#print axioms details
#print axioms minimum_configured
end
end Chess.Post
