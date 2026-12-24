import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Board.LineIssue
namespace BitSearch.Fast.Site
set_option maxHeartbeats 700000
variable {b : Board} {g : Geo} {c d j i : Nat} {m : Move}

def ticket (d j : Nat) : Nat :=
  if d==0 then (if j==0 then 1 else 2) else (if j==0 then 4 else 8)

theorem clears (hd : d=0 ∨ d=1) (hj : j=0 ∨ j=1)
    (name : i=kingId d ∨ i=rookId d j) (w : Nat) : remRights w i &&& ticket d j=0 := by
  have small (x y : Nat) (e : x &&& y=0) : w &&& x &&& y=0 := by
    rw [Nat.and_assoc,e,Nat.and_zero]
  rcases name with rfl|rfl <;> rcases hd with rfl|rfl <;> rcases hj with rfl|rfl <;>
    simp only [kingId,rookId,Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.reduceAdd,remRights] <;>
    apply small <;> decide

theorem Safe.retains (h : Safe b m c) (pay : Nat) (hd : d=0 ∨ d=1) (hj : j=0 ∨ j=1)
    (ok : castleFlag (b.make m pay) d j=false) (name : i=kingId d ∨ i=rookId d j) :
    (b.make m pay).pos i = b.pos i := by
  have high : i<32 := by rcases name with rfl|rfl <;>
    rcases hd with rfl|rfl <;> rcases hj with rfl|rfl <;> decide
  have live : remRights (remRights b.flags m.id) m.cap &&& ticket d j ≠ 0 := by
    rw [castleFlag,(Edit.make_bytes _ _ _).2,beq_eq_false_iff_ne] at ok;exact ok
  have no (t : m.id=kingId d ∨ m.id=rookId d j) : False :=
    live (rem_mask (clears hd hj t b.flags) m.cap)
  have a : m.id≠i := by intro e; apply no; rw [e]; exact name
  have u : m.cap≠i := by
    intro e;apply live;rw [e];exact clears hd hj name _
  have r : m.castle≠i := by
    intro e
    obtain ⟨_,king,⟨f,both,rook⟩,_,_,_,_⟩ := h.fort (by arith)
    have turn : c=d := by
      have side := h.side
      simp only [kingId,rookId] at name rook
      arith
    exact no (.inl (king.trans (congrArg _ turn)))
  rw [h.posEdit pay high,if_neg r,if_neg a,if_neg u]

theorem Safe.present (h : Safe b m c) (pay : Nat) (hi : i<32) (on : b.pos i<64)
    (diff : m.cap≠i) : (b.make m pay).pos i<64 := by
  rw [h.posEdit pay hi]
  split
  · next e => exact (h.fort (by arith)).2.2.2.2.1
  · split
    · exact h.dest
    · exact on

theorem Safe.whiteLive (h : Safe b m c) (pay : Nat) (hi : i<16) (on : b.pos i<64)
    (survives : c=1 → m.cap≠i) : (b.make m pay).pos i<64 := by
  apply h.present pay (by arith) on
  rcases h.side with w|d
  · intro eq
    have bound := (h.taken (by arith)).2.2.2 w
    arith
  · exact survives d

theorem Safe.kingLive (h : Safe b m c) (v : Whole b c) (pay : Nat) (hd : d=0 ∨ d=1) :
    (b.make m pay).pos (kingId d)<64 := by
  have lim : kingId d<32 := by rcases hd with rfl|rfl <;> decide
  apply h.present pay lim (v.live _ hd)
  intro eq
  have no := (h.taken (by arith)).2.2.1
  rw [eq] at no
  rcases hd with rfl|rfl <;> contradiction

theorem Safe.flags (h : Safe b m c) (v : Whole b c) (pay : Nat) (hd : d=0 ∨ d=1)
    (hj : j=0 ∨ j=1) (ok : castleFlag (b.make m pay) d j=false) :
    (b.make m pay).pos (kingId d)=homeK d ∧ (b.make m pay).pos (rookId d j)=homeR d j := by
  rw [h.retains pay hd hj ok (.inl rfl),h.retains pay hd hj ok (.inr rfl)]
  apply v.flags _ _ hd hj
  apply Bool.eq_false_iff.mpr
  intro bad
  rw [castleFlag,beq_iff_eq] at bad
  rw [castleFlag,(Edit.make_bytes _ _ _).2,rem_mask (rem_mask bad m.id) m.cap] at ok
  contradiction

#print axioms Safe.flags
#print axioms Safe.whiteLive
#print axioms Safe.kingLive
end BitSearch.Fast.Site
