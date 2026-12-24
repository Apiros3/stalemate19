import Stalemate.Search.Reference.SearchPrices
namespace Chess.Cpp
open Ledger Kind Groups
inductive Walls (f : Surface) : Pos → List Move → Prop
  | nil {p} (fixed : Fixed f p) : Walls f p []
  | cons {p k m ms} (fixed : Fixed f p) (ok : allowed p k m=true)
      (tail : Walls f (after p k m) ms) : Walls f p (m::ms)

variable {f : Surface} {p : Pos} {ms : List Move} {k : Kind} {m : Move}
theorem Walls.here (h : Walls f p ms) : Fixed f p := by cases h <;> assumption

theorem Walls.step (h : Walls f p (m::ms)) (ok : allowed p k m=true) :
    Walls f (after p k m) ms := by
  cases h with
  | cons _ other t =>
    have e := (mover ok).symm.trans (mover other)
    cases e; exact t

end Chess.Cpp
