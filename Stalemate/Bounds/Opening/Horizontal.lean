import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Opening.Pins
namespace Chess
open Kind

theorem horizontal_line {x r : Nat} {a k : Sq} (rank : k.2 = r)
    (seg : between a k (x,r) = true) :
    a.2 = r ∧ mid a.1 k.1 x ∧ diag a k = false := by
  simp only [between,decide_eq_true_eq,mid,diag,decide_eq_false_iff_not] at seg ⊢
  rcases seg with h|h|h|h <;> arith

/-- A ready pawn on the king's rank requires an actual rook or queen
    beyond it. A geometrically aligned bishop cannot supply this pin. -/
theorem horizontal_pinned {p : Pos} {x : Nat} (h : stale p = true)
    (rank : (p.royal p.turn).2 = home p.turn) (hx : x < 8)
    (live : ready p.board p.turn x = true) :
    ∃ a, Pin p x a ∧ ∃ k, p.board a = some (!p.turn,k) ∧ (k=rook ∨ k=queen) := by
  let s := (x,home p.turn)
  let t := (x,front p.turn)
  let b := shift p.board s t (p.turn,pawn)
  let k := p.royal p.turn
  have hit : attacked b p.turn k = true := no_push h hx live
  obtain ⟨a,ha,d,z,occ,enemy,att⟩ := (attack_iff ..).mp hit
  have prev : p.board a = some (d,z) := by
    unfold b shift at occ
    split at occ
    · simp at occ
      exact (enemy occ.1.symm).elim
    · split at occ
      · contradiction
      · exact occ
  have pre : attacks p.board d z a k ≠ true := by
    intro bad
    have hn : inCheck p = true := (attack_iff ..).mpr ⟨a,ha,d,z,prev,enemy,bad⟩
    simp [stale,hn] at h
  obtain ⟨opn,blk⟩ := moved_off_line att pre
  have seg : between a k s = true := by
    apply Decidable.byContradiction; intro hns
    apply blk
    apply (clear_iff ..).mpr
    intro u hu hu'
    have hv := (clear_iff ..).mp opn u hu hu'
    unfold b shift at hv
    split at hv
    · contradiction
    · split at hv
      · subst u; exact absurd hu' hns
      · exact hv
  have notDiag : diag a k = false := (horizontal_line rank seg).2.2
  have slider : z=rook ∨ z=queen := by
    cases z <;> first | exact False.elim (pre att) | simp [attacks,notDiag] at att ⊢
  have de : d = !p.turn := by
    have op : ∀ a b : Bool, a ≠ b → a = !b := by decide
    exact op _ _ enemy
  exact ⟨a,⟨ha,⟨d,z,prev,enemy,slider.imp_right Or.inr⟩,seg,opn⟩,z,by rw [← de]; exact prev,slider⟩
end Chess
