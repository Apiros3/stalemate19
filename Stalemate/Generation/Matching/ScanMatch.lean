import Stalemate.Generation.Matching.ScanMatchGo
import Stalemate.Generation.Matching.PayResolve
/-! The Boolean matching filter can be applied directly to the emitted
candidate. Its soundness does not need the capture metric. -/
namespace Chess.Post.Match.Scan
open Ledger Kind Cpp Cpp.Survivor Endpoint Generator.Cpp Reconstruct
open scoped Chess.Generator.Scan.Geo Chess.Generator.Scan
variable {row : Raw} {a : Pay} {t j : Request} {x : Sq} {ts : List Request}
  {w z b W Z B : Nat}

variable {q : Pos} {l r : Labels} {n : Nat} {cs : Option Bool}
  {ms : List Move} {st : GState} {sub : List Sq}

theorem on_board {xs : List Pay} (p : Receipts (actualTable row) q r w z b xs) :
    Receipts (restricted row) q r w z b xs := by
  refine ⟨?_,p.present,p.apart,?_⟩
  · intro a m
    have h := p.entries _ m
    exact ⟨h.living,h.label,h.colour,⟨h.admitted,h.living.1⟩,h.low,h.opens,h.link,h.zero⟩
  · exact ⟨p.funds.white,p.funds.quiet,p.funds.black,p.funds.paid,p.funds.first⟩

theorem success_of_play (size : n=17 ∨ n=18) (pl : Plans cs (startAt n) birth ms q l)
    (len : 2≤ms.length) (lim : ms.length≤n)
    (ready : ReadyRow n (cppPaths.paths cs (actual q l)) q l cs st sub) :
    let x := recordRow n q l cs st sub
    success (restricted x) (freeWhite x).toNat (leftQuiet st) (leftBlack q l) := by
  have start : startAt n=Chess.start ∨ startAt n=darkStart := by
    rcases size with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  obtain ⟨r,people⟩ := persons_of_trace pl.trace start (by omega)
  obtain ⟨b,schedule⟩ := payments size _ _ _ _ _ _ pl len lim ready r people
  have h := ready.gen.through
  have funds := receipts size pl lim people h.actual.ok.valid schedule
  exact assign (geometry ready.spec h _) people (on_board funds)

theorem test_passes (size : n=17 ∨ n=18) (pl : Plans cs (startAt n) birth ms q l)
    (len : 2≤ms.length) (lim : ms.length≤n)
    (ready : ReadyRow n (cppPaths.paths cs (actual q l)) q l cs st sub) :
    let x := recordRow n q l cs st sub
    test x (freeWhite x).toNat (leftQuiet st) (leftBlack q l)=true :=
  passes (success_of_play size pl len lim ready)

#print axioms test_passes
end Chess.Post.Match.Scan

