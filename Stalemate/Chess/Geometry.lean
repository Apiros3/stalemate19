import Stalemate.Chess.Rules
namespace Chess
open Kind

theorem mem_squares (s : Sq) : s ∈ squares ↔ s.1 < 8 ∧ s.2 < 8 := by
  rcases s with ⟨x,y⟩
  simp [squares,files]

theorem clear_iff (b : Board) (a k : Sq) : clear b a k = true ↔
    ∀ u ∈ squares, between a k u = true → b u = none := by
  simp only [clear,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  apply forall_congr'; intro u
  apply forall_congr'; intro _
  cases between a k u <;> simp

theorem attack_iff (b : Board) (c : Side) (k : Sq) :
    attacked b c k = true ↔
      ∃ a ∈ squares, ∃ d t, b a = some (d,t) ∧ d ≠ c ∧ attacks b d t a k = true := by
  simp only [attacked,List.any_eq_true]
  apply exists_congr; intro a
  apply and_congr_right; intro _
  cases ha : b a with
  | none => simp
  | some v => rcases v with ⟨d,t⟩; cases d <;> simp [and_assoc]

theorem moved_off_line {b b' : Board} {a k : Sq} {d : Side} {t : Kind}
    (afterHit : attacks b' d t a k = true) (beforeSafe : attacks b d t a k ≠ true) :
    clear b' a k = true ∧ clear b a k ≠ true := by
  unfold Ne at beforeSafe
  cases t <;> simp only [attacks,Bool.and_eq_true] at afterHit beforeSafe
  all_goals try exact False.elim (beforeSafe afterHit)
  all_goals exact ⟨afterHit.2.2, fun hc => beforeSafe ⟨afterHit.1,afterHit.2.1,hc⟩⟩

theorem push_exposes {b : Board} {c : Side} {k s t : Sq}
    (safe : attacked b c k = false)
    (hit : attacked (shift b s t (c,pawn)) c k = true) :
    ∃ a ∈ squares, (∃ d z, b a = some (d,z) ∧ d ≠ c ∧ (z=rook ∨ z=bishop ∨ z=queen)) ∧
        between a k s = true ∧ clear (shift b s t (c,pawn)) a k = true := by
  obtain ⟨a,ha,d,z,occ,enemy,h⟩ := (attack_iff ..).mp hit
  have prev : b a = some (d,z) := by
    unfold shift at occ
    split at occ
    · simp_all
    · split at occ <;> simp_all
  have pre : attacks b d z a k ≠ true := by
    intro bad
    have hn := (attack_iff ..).mpr ⟨a,ha,d,z,prev,enemy,bad⟩
    simp_all
  obtain ⟨opn,blk⟩ := moved_off_line h pre
  have slider : z=rook ∨ z=bishop ∨ z=queen := by
    cases z <;> simp_all [attacks]
  refine ⟨a,ha,⟨d,z,prev,enemy,slider⟩,?_,opn⟩
  apply Decidable.byContradiction; intro hns
  apply blk
  apply (clear_iff ..).mpr
  intro u hu hu'
  have hu₀ := (clear_iff ..).mp opn u hu hu'
  unfold shift at hu₀
  split at hu₀
  · contradiction
  · split at hu₀
    · subst u; exact absurd hu' hns
    · exact hu₀

def ready (b : Board) (c : Side) (x : Nat) :=
  decide (b (x,home c) = some (c,pawn) ∧ b (x,front c) = none)

theorem no_push {p : Pos} (mate : stale p = true) {x : Nat} (hx : x < 8)
    (h : ready p.board p.turn x = true) :
    attacked (shift p.board (x,home p.turn) (x,front p.turn) (p.turn,pawn))
      p.turn (p.royal p.turn) = true := by
  let s : Sq := (x, home p.turn)
  let t : Sq := (x, front p.turn)
  have hn : hasMove p = false := by simpa [stale] using (show (!hasMove p) = true from
    (Bool.and_eq_true ..).mp mate |>.2)
  have hs : s ∈ squares := (mem_squares s).mpr ⟨hx,by simp [s,home]; split <;> decide⟩
  have ht : t ∈ squares := (mem_squares t).mpr ⟨hx,by simp [t,front]; split <;> decide⟩
  have rh := of_decide_eq_true h
  have hh := List.any_eq_false.mp hn s hs
  rw [rh.1] at hh
  apply Decidable.byContradiction; intro e
  apply hh
  apply (Bool.and_eq_true ..).mpr
  refine ⟨by simp, List.any_eq_true.mpr ⟨t,ht,(Bool.or_eq_true ..).mpr (.inl ?_)⟩⟩
  clear hh hn mate hs ht h
  rcases p with ⟨b,c,k,r,ep⟩
  cases c <;> simp [s,t,home,front] at rh e ⊢ <;>
    simp [allowed,inside,canLand,home,front,back,pseudo,pawnOK,nextRank,after,promotes,
      isCastle,takeEP,e,rh.1,rh.2,hx]
end Chess
