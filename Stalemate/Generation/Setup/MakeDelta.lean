import Stalemate.Generation.Setup.MakeObserve
/-! Effects of the actual byte edits on the White locations, kinds
and castling eligibility, including captures and Black castles. -/
namespace BitSearch.Fast
open BitSearch.Correct
variable {b : Board} {m : Move} {r : Config} {pay : Nat} {p : Bool}

theorem WhiteShape.safe (h : WhiteShape b m) : Edit.FrameSafe b m :=
  ⟨h.len,Nat.lt_trans h.id (by decide),h.source,h.dest,h.victim,
    by rw [h.ordinary]; intro bad; contradiction⟩

theorem BlackShape.safe (h : BlackShape b m) : Edit.FrameSafe b m :=
  ⟨h.len,h.range,h.source,h.dest,fun yes => (h.victim yes).2,h.rook⟩

theorem WhiteShape.slide (h : WhiteShape b m) (pay : Nat) :
    Slide b (b.make m pay) m.id m.dst m.pr := by
  refine ⟨h.id,h.source,?_,h.dest,h.empty,?_,?_⟩
  · simp [Edit.pos h.safe h.id]
  · intro no
    simp [Edit.kind h.safe h.id,no]
  · intro j hj ne
    have enemy := h.enemy
    simp [Edit.pos h.safe hj,Edit.kind h.safe hj,Ne.symm ne,show m.cap≠j by omega]

theorem BlackShape.others (h : BlackShape b m) :
    SameExcept b (b.make m 0) m.cap := by
  intro j hj ne
  have id := h.id
  simp [Edit.pos h.safe hj,Edit.kind h.safe hj,Ne.symm ne,show m.id≠j by omega]

theorem BlackShape.dead (h : BlackShape b m) (taken : m.cap<32) :
    (b.make m 0).pos m.cap=64 := by
  have id := h.id
  have cap := (h.victim taken).1
  simp [Edit.pos h.safe cap,show m.id≠m.cap by omega]

theorem rem_mask {x mask : Nat} (zero : x &&& mask=0) (i : Nat) :
    remRights x i &&& mask=0 := by
  have scrub (z : Nat) : x &&& z &&& mask=0 := by
    rw [Nat.and_comm x z,Nat.and_assoc,zero,Nat.and_zero]
  unfold remRights
  split <;> first | exact zero | exact scrub _

theorem unbroken (h : broken r (b.make m pay) p=false) : broken r b p=false := by
  rw [broken,(Edit.make_bytes _ _ _).2] at h
  apply Bool.eq_false_iff.mpr
  intro bad
  simp only [broken,Bool.and_eq_true,beq_iff_eq] at bad
  have next := rem_mask (rem_mask bad.2 m.id) m.cap
  simp [bad.1,next] at h

#print axioms WhiteShape.slide
#print axioms BlackShape.others
#print axioms BlackShape.dead
#print axioms unbroken
end BitSearch.Fast
