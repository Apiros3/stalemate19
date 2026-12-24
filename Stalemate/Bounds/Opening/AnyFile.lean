import Stalemate.Bounds.Opening.Capture
namespace Chess
theorem pin_far_any {p : Pos} {x : Nat} {a : Sq} (h : stale p = true)
    (hs : (p.royal p.turn).2 = back p.turn) (hx : x < 8)
    (live : ready p.board p.turn x = true) (pa : Pin p x a) : a.2 ≠ front p.turn := by
  exact pin_far_file (f:=(p.royal p.turn).1) h (Prod.ext rfl hs) hx live pa
end Chess
