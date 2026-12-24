import Stalemate.Search.Reference.SearchModel
import Stalemate.Search.Reference.SearchPlan
import Stalemate.Bounds.Groups.GroupGeometry
namespace Chess.Groups
open Cpp Kind Ledger

def arrival (p : Pos) (l : Labels) (k : Kind) (m : Move) : Arrival :=
  ⟨m.dst,(p.board (victim p k m)).map fun _ => (l (victim p k m)).origin⟩

def events (p : Pos) (l : Labels) : List Move → List Arrival
  | [] => []
  | m::ms =>
    let k := asKind p m.src
    let rest := events (after p k m) (record 5 p l k m) ms
    if p.turn=black then arrival p l k m :: rest else rest

variable {p q : Pos} {k : Kind} {m : Move} {l out : Labels} {ms : List Move}

theorem mover (ok : allowed p k m=true) : asKind p m.src=k := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp [asKind,ok.1.1.1.1.2]

theorem events_cons (ok : allowed p k m=true) (l : Labels) (ms : List Move) :
    events p l (m::ms) =
      let rest := events (after p k m) (record 5 p l k m) ms
      if p.turn=black then arrival p l k m :: rest else rest := by rw [events,mover ok]

end Chess.Groups
