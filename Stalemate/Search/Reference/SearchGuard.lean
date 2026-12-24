import Stalemate.Search.Reference.SearchTravel
import Stalemate.Bounds.Ledger.MovePrice

namespace Chess.Cpp
open Kind Ledger

def consumes (tg : Targets) (p : Pos) (l : Labels) (k : Kind) (m : Move) : Nat :=
  if p.turn && !isCastle k m && (tg (l m.src).origin).isNone then 1 else 0

def sourceOK (tg : Targets) (p : Pos) (l : Labels) (pending : Option Bool)
    (ex : Nat) (k : Kind) (m : Move) : Bool :=
  !p.turn || decide (ex ≠ 0) || pending.isSome ||
    (tg (l m.src).origin).isSome && decide (0 < cost tg (l m.src).origin k m.src)

def stepOK (tg : Targets) (p : Pos) (l : Labels) (pending : Option Bool)
    (ex sp : Nat) (k : Kind) (m : Move) : Bool :=
  let i := (l m.src).origin
  if p.turn then
    if isCastle k m then decide (pending = some (short m))
    else !involved pending i && match tg i with
      | none => decide (0 < sp)
      | some goal =>
        (!promotes p.turn k m.dst || decide (m.promote=goal.kind)) &&
        ((pending.isSome && decide (m.src=goal.square)) ||
          decide (cost tg i k m.dst + 1 ≤ cost tg i k m.src + ex))
  else (p.board (victim p k m)).isNone || (tg (l (victim p k m)).origin).isNone

def remaining (pending : Option Bool) (p : Pos) (k : Kind) (m : Move) :=
  if p.turn && isCastle k m then none else pending
end Chess.Cpp
