import Stalemate.Search.Reference.SearchTravel
namespace Chess.Cpp
open Kind Ledger

variable {p : Pos} {k : Kind} {s t u : Sq} {m : Move}

def hopCheck (s t : Sq) : Bool :=
  if (one s.1 t.1 && two s.2 t.2) || (two s.1 t.1 && one s.2 t.2) then
    squares.all fun u => decide (hops s u ≤ hops t u + 1)
  else true

set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem all_hops : (squares.all fun s => squares.all (hopCheck s)) = true := by
  decide +kernel

theorem zero_hops :
    (squares.all fun s => squares.all fun t => decide (hops s t = 0 ↔ s=t)) = true := by
  decide +kernel

theorem hop_triangle (step : OfficerStep knight s t) (hu : u ∈ squares) :
    hops s u ≤ hops t u + 1 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp all_hops s step.1) t step.2.1
  have move := ((Bool.and_eq_true ..).mp step.2.2.2).2
  simp only [hopCheck,move,if_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h u hu)

theorem hop_zero (hs : s ∈ squares) (ht : t ∈ squares) :
    hops s t = 0 ↔ s=t :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp zero_hops s hs) t ht)

#print axioms hop_triangle
end Chess.Cpp
