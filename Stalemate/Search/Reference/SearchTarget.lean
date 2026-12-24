import Stalemate.Search.Reference.SearchPlan
namespace Chess.Cpp
open Ledger
def actual (q : Pos) (l : Labels) : Targets :=
  fun i => (findWhite q l i).map (fun x => ⟨x.1,x.2⟩)
end Chess.Cpp
