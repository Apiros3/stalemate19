import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Opening.Pins

namespace Chess
open Kind

-- A pin to the home king with a pinner on the third rank must be diagonal.
private theorem near_pin {f : Nat} {a : Sq} {c : Side} {x : Nat}
    (line : between a (f,back c) (x,home c) = true)
    (rank : a.2 = front c) (off : a.1 ≠ x) :
    one x a.1 = true := by
  cases c <;> simp only [between,decide_eq_true_eq,mid,back,home,front,one,
    Bool.false_eq_true,if_false,if_true] at line rank ⊢ <;> rcases line with h|h|h|h <;> omega

-- Any farther attacker revealed along that ray would be screened by the capturing pawn.
private theorem beyond {f : Nat} {a b : Sq} {c : Side} {x : Nat}
    (line : between a (f,back c) (x,home c) = true)
    (other : between b (f,back c) (x,home c) = true)
    (rank : a.2 = front c) (off : a.1 ≠ x) (ne : b ≠ a) :
    between b (f,back c) a = true := by
  have diff : ¬(b.1=a.1 ∧ b.2=a.2) := fun h => ne (Prod.ext h.1 h.2)
  cases c <;> simp only [between,decide_eq_true_eq,mid,back,home,front,
    Bool.false_eq_true,if_false,if_true] at line other rank ⊢ <;>
    rcases line with h|h|h|h
  all_goals try (exfalso; arith)
  all_goals right; right
  all_goals first | (left; rcases other with g|g|g|g <;> arith) | (right; rcases other with g|g|g|g <;> arith)

-- The attacker after a capture has to survive the move and the vacated square
-- must lie strictly between the attacker and the king.
private theorem capture_exposes {b : Board} {c : Side} {k s t : Sq}
    (safe : attacked b c k = false)
    (hit : attacked (shift b s t (c,pawn)) c k = true) :
    ∃ a, a ≠ t ∧ between a k s = true ∧ clear (shift b s t (c,pawn)) a k = true := by
  obtain ⟨a,ha,d,z,occ,enemy,h⟩ := (attack_iff ..).mp hit
  have ne : a ≠ t := by
    intro eq
    simp [shift,eq] at occ
    exact enemy occ.1.symm
  have prev : b a = some (d,z) := by
    simp only [shift,if_neg ne] at occ
    split at occ
    · contradiction
    · exact occ
  have pre : attacks b d z a k ≠ true := by
    intro bad
    have hn := (attack_iff ..).mpr ⟨a,ha,d,z,prev,enemy,bad⟩
    rw [safe] at hn
    contradiction
  obtain ⟨opn,blk⟩ := moved_off_line h pre
  refine ⟨a,ne,?_,opn⟩
  apply Decidable.byContradiction
  intro hns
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

private theorem no_capture {p : Pos} (mate : stale p = true) {x : Nat} (hx : x < 8)
    (live : ready p.board p.turn x = true) {a : Sq} (ha : a ∈ squares)
    {d : Side} {z : Kind} (atA : p.board a = some (d,z)) (enemy : d ≠ p.turn)
    (nonKing : z ≠ king) (rank : a.2 = front p.turn) (diagStep : one x a.1 = true) :
    attacked (shift p.board (x,home p.turn) a (p.turn,pawn))
      p.turn (p.royal p.turn) = true := by
  let s : Sq := (x, home p.turn)
  have hn : hasMove p = false := by simpa using (show (!hasMove p) = true from
    (Bool.and_eq_true ..).mp mate |>.2)
  have hs : s ∈ squares := (mem_squares s).mpr ⟨hx,by simp [s,home]; split <;> decide⟩
  have rh := of_decide_eq_true live
  have hh := List.any_eq_false.mp hn s hs
  rw [rh.1] at hh
  apply Decidable.byContradiction
  intro e
  apply hh
  apply (Bool.and_eq_true ..).mpr
  refine ⟨by simp, List.any_eq_true.mpr ⟨a,ha,(Bool.or_eq_true ..).mpr (.inl ?_)⟩⟩
  have notSame : x ≠ a.1 := by
    have hh' := of_decide_eq_true diagStep
    omega
  have hi : inside a = true := decide_eq_true ((mem_squares a).mp ha)
  clear hh hn mate hs ha live
  rcases p with ⟨b,c,k,r,ep⟩
  cases c <;> simp [s,home,front,inside,rank] at rh e hi atA enemy ⊢ <;>
    simp [s,allowed,inside,canLand,home,front,back,pseudo,pawnOK,nextRank,after,promotes,
      isCastle,takeEP,e,rh.1,hi,hx,atA,enemy,nonKing,notSame,rank,diagStep]

theorem pin_far_file {f : Nat} {p : Pos} {x : Nat} {a : Sq} (h : stale p = true)
    (hs : p.royal p.turn = (f,back p.turn)) (hx : x < 8)
    (live : ready p.board p.turn x = true) (pa : Pin p x a) :
    a.2 ≠ front p.turn := by
  intro rank
  obtain ⟨ha,⟨d,z,atA,enemy,slider⟩,line,_⟩ := pa
  have nonKing : z ≠ king := by rcases slider with rfl|rfl|rfl <;> decide
  have off : a.1 ≠ x := by
    intro eq
    have same : a = (x,front p.turn) := Prod.ext eq rank
    rw [same,(of_decide_eq_true live).2] at atA
    contradiction
  rw [hs] at line
  have hit := no_capture h hx live ha atA enemy nonKing rank (near_pin line rank off)
  have safe : inCheck p = false := by
    simpa using (show (!inCheck p) = true from ((Bool.and_eq_true ..).mp h).1)
  obtain ⟨b,ne,other,cl⟩ := capture_exposes safe hit
  rw [hs] at other cl
  have empty := (clear_iff ..).mp cl _ ha (beyond line other rank off ne)
  simp [shift] at empty

theorem pin_far {p : Pos} {x : Nat} {a : Sq} (h : stale p = true)
    (hs : p.royal p.turn = (4,back p.turn)) (hx : x < 8)
    (live : ready p.board p.turn x = true) (pa : Pin p x a) :
    a.2 ≠ front p.turn := pin_far_file h hs hx live pa

end Chess
