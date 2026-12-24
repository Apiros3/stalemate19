import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Chess.Geometry

namespace Chess
open Kind

/-- The slider on a would check if the single intervening piece on s disappeared. -/
def AbsolutePin (p : Pos) (s a : Sq) : Prop :=
  a ∈ squares ∧
  (∃ d z, p.board a = some (d,z) ∧ d ≠ p.turn ∧
    (z = rook ∨ z = bishop ∨ z = queen) ∧
    attacks (fun u => if u=s then none else p.board u) d z a (p.royal p.turn) = true) ∧
  between a (p.royal p.turn) s = true ∧
  (∀ u ∈ squares, between a (p.royal p.turn) u = true → u ≠ s → p.board u = none)

private theorem officer_exposes {p : Pos} {s t : Sq} {z : Kind}
    (mate : stale p = true) (hs : s ∈ squares) (ht : t ∈ squares)
    (piece : p.board s = some (p.turn,z)) (np : z ≠ pawn) (nk : z ≠ king)
    (reach : attacks p.board p.turn z s t = true) (land : canLand p t = true) :
    attacked (shift p.board s t (p.turn,z)) p.turn (p.royal p.turn) = true := by
  have hn : hasMove p = false := by simpa using (show (!hasMove p) = true from
    (Bool.and_eq_true ..).mp mate |>.2)
  have hh := List.any_eq_false.mp hn s hs
  rw [piece] at hh
  apply Decidable.byContradiction
  intro safe
  simp only [Bool.not_eq_true] at safe
  apply hh
  apply (Bool.and_eq_true ..).mpr
  refine ⟨by simp, List.any_eq_true.mpr ⟨t,ht,(Bool.or_eq_true ..).mpr (.inl ?_)⟩⟩
  have hi : inside s = true := decide_eq_true ((mem_squares s).mp hs)
  have hj : inside t = true := decide_eq_true ((mem_squares t).mp ht)
  simp [allowed,hi,hj,piece,np,nk,land,promotes,pseudo,isCastle,reach,after,takeEP,safe]

/-- Every otherwise legal ordinary piece move in stalemate exposes a slider.
    Its destination neither captures the slider nor screens the king. -/
theorem officer_pin {p : Pos} {s t : Sq} {z : Kind}
    (mate : stale p = true) (hs : s ∈ squares) (ht : t ∈ squares)
    (piece : p.board s = some (p.turn,z)) (np : z ≠ pawn) (nk : z ≠ king)
    (reach : attacks p.board p.turn z s t = true) (land : canLand p t = true) :
    ∃ a, AbsolutePin p s a ∧ t ≠ a ∧ between a (p.royal p.turn) t = false := by
  have safe : inCheck p = false := by
    simpa using (show (!inCheck p) = true from ((Bool.and_eq_true ..).mp mate).1)
  have hit := officer_exposes mate hs ht piece np nk reach land
  obtain ⟨a,ha,d,k,occ,enemy,threat⟩ := (attack_iff ..).mp hit
  have ne : t ≠ a := by
    intro eq
    simp [shift,eq] at occ
    exact enemy occ.1.symm
  have prev : p.board a = some (d,k) := by
    simp only [shift,if_neg (Ne.symm ne)] at occ
    split at occ
    · contradiction
    · exact occ
  have pre : attacks p.board d k a (p.royal p.turn) ≠ true := by
    intro bad
    have hn : inCheck p = true := (attack_iff ..).mpr ⟨a,ha,d,k,prev,enemy,bad⟩
    rw [safe] at hn
    contradiction
  obtain ⟨opn,blk⟩ := moved_off_line threat pre
  have slider : k = rook ∨ k = bishop ∨ k = queen := by
    cases k <;> simp_all [attacks]
  have sole : ∀ u ∈ squares, between a (p.royal p.turn) u = true → u ≠ s → p.board u = none := by
    intro u hu line other
    have free := (clear_iff ..).mp opn _ hu line
    simp [shift,other] at free
    split at free
    · contradiction
    · exact free
  have line : between a (p.royal p.turn) s = true := by
    apply Decidable.byContradiction
    intro no
    apply blk
    apply (clear_iff ..).mpr
    intro u hu inter
    exact sole u hu inter (by intro e; subst u; contradiction)
  have openRay : clear (fun u => if u=s then none else p.board u) a (p.royal p.turn) = true := by
    apply (clear_iff ..).mpr
    intro u hu inter
    split
    · rfl
    · next h => exact sole _ hu inter h
  refine ⟨a,⟨ha,⟨d,k,prev,enemy,slider,?_⟩,line,sole⟩,ne,?_⟩
  · rcases slider with rfl|rfl|rfl <;> simpa [attacks,opn,openRay] using threat
  · cases h : between a (p.royal p.turn) t
    · rfl
    · have empty := (clear_iff ..).mp opn _ ht h
      simp [shift] at empty

theorem knight_pinned_or_blocked {p : Pos} {s : Sq} (h : stale p = true)
    (hs : s ∈ squares) (piece : p.board s = some (p.turn,knight)) :
    (∃ a, AbsolutePin p s a) ∨
      ∀ t ∈ squares, attacks p.board p.turn knight s t = true → canLand p t = false := by
  -- Decide the obstruction on the 64 destinations, where a legal landing
  -- supplies an actual pin witness via officer_pin.
  by_cases movable : ∃ t ∈ squares, attacks p.board p.turn knight s t = true ∧ canLand p t = true
  · obtain ⟨t,ht,step,land⟩ := movable
    obtain ⟨a,pa,_⟩ := officer_pin h hs ht piece (by decide) (by decide) step land
    exact .inl ⟨a,pa⟩
  · right
    intro t ht step
    cases land : canLand p t
    · rfl
    · exact False.elim (movable ⟨t,ht,step,land⟩)

private theorem rays_order {a b k s : Sq} (ha : between a k s = true)
    (hb : between b k s = true) (ne : a ≠ b) :
    between a k b = true ∨ between b k a = true := by
  have diff : ¬(a.1=b.1 ∧ a.2=b.2) := fun h => ne (Prod.ext h.1 h.2)
  simp only [between,decide_eq_true_eq,mid] at ha hb ⊢
  rcases ha with h|h|h|h <;> rcases hb with f|f|f|f
  all_goals try (exfalso; arith)
  · by_cases g : mid a.2 k.2 b.2
    · left; left; unfold mid at g; arith
    · right; left; unfold mid at g; arith
  · by_cases g : mid a.1 k.1 b.1
    · left; right; left; unfold mid at g; arith
    · right; right; left; unfold mid at g; arith
  · by_cases g : mid a.1 k.1 b.1
    · left; right; right; left; unfold mid at g; arith
    · right; right; right; left; unfold mid at g; arith
  · by_cases g : mid a.1 k.1 b.1
    · left; right; right; right; unfold mid at g; arith
    · right; right; right; right; unfold mid at g; arith

private theorem closer_line {a k s u : Sq} (hs : between a k s = true)
    (hu : between s a u = true) :
    between a k u = true ∧ u ≠ s := by
  have ne : u ≠ s := by
    intro eq
    subst u
    simp only [between,decide_eq_true_eq,mid] at hu
    arith
  refine ⟨?_,ne⟩
  simp only [between,decide_eq_true_eq,mid] at hs hu ⊢
  rcases hs with h|h|h|h <;> rcases hu with f|f|f|f
  all_goals try (exfalso; arith)
  · left; arith
  · right; left; arith
  · right; right; left; arith
  · right; right; right; arith

theorem pin_unique {p : Pos} {s a b : Sq} (ha : AbsolutePin p s a)
    (hb : AbsolutePin p s b) : a = b := by
  apply Decidable.byContradiction
  intro ne
  obtain ⟨ma,⟨_,_,oa,da,_⟩,la,sa⟩ := ha
  obtain ⟨mb,⟨_,_,ob,db,_⟩,lb,sb⟩ := hb
  rcases rays_order la lb ne with u|v
  · have bs : b ≠ s := by intro e; rw [e] at lb; simp [between,mid] at lb
    rw [sa b mb u bs] at ob
    contradiction
  · have ax : a ≠ s := by intro e; rw [e] at la; simp [between,mid] at la
    rw [sb a ma v ax] at oa
    contradiction

/-- A pinned officer that moves along its pin could take the attacking slider.
    This rules out queens, rooks pinned along a file or rank, and bishops on a diagonal. -/
theorem pin_incompatible {p : Pos} {s a : Sq} {z : Kind}
    (mate : stale p = true) (hs : s ∈ squares)
    (piece : p.board s = some (p.turn,z)) (np : z ≠ pawn) (nk : z ≠ king)
    (pa : AbsolutePin p s a) :
    z ≠ queen ∧ (z = rook → orth s a = false) ∧ (z = bishop → diag s a = false) := by
  have ha := pa.1
  obtain ⟨d,f,enemy,opp,slide,_⟩ := pa.2.1
  have dif : s ≠ a := by
    intro eq
    rw [eq,enemy] at piece
    exact opp (Prod.mk.inj (Option.some.inj piece)).1
  have land : canLand p a = true := by
    have nf : f ≠ king := by rcases slide with rfl|rfl|rfl <;> decide
    simp [canLand,enemy,opp,nf]
  have ray : clear p.board s a = true := by
    apply (clear_iff ..).mpr
    intro u hu hit
    obtain ⟨hu',ne⟩ := closer_line pa.2.2.1 hit
    exact pa.2.2.2 _ hu hu' ne
  have cannot : attacks p.board p.turn z s a ≠ true := by
    intro reach
    obtain ⟨b,pb,ne,_⟩ := officer_pin mate hs ha piece np nk reach land
    exact ne (pin_unique pa pb)
  have straight : orth s a = true ∨ diag s a = true := by
    have line := pa.2.2.1
    simp only [between,orth,diag,decide_eq_true_eq] at line ⊢
    rcases line with g|g|g|g <;> omega
  constructor
  · intro q
    subst z
    rcases straight with ort|dia
    · exact cannot (by simp [attacks,dif,ort,ray])
    · exact cannot (by simp [attacks,dif,dia,ray])
  constructor
  · intro r
    subst z
    simpa [attacks,dif,ray] using cannot
  · intro b
    subst z
    simpa [attacks,dif,ray] using cannot

theorem queen_blocked {p : Pos} {s t : Sq} (h : stale p = true)
    (hs : s ∈ squares) (ht : t ∈ squares) (piece : p.board s = some (p.turn,queen))
    (reach : attacks p.board p.turn queen s t = true) : canLand p t = false := by
  cases land : canLand p t
  · rfl
  · obtain ⟨a,pa,_⟩ := officer_pin h hs ht piece (by decide) (by decide) reach land
    exact False.elim ((pin_incompatible h hs piece (by decide) (by decide) pa).1 rfl)
end Chess
