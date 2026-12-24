import Stalemate.Bitboard.Board.LineStage
namespace BitSearch.Fast.Site
open BitSearch.Correct Edit
set_option maxHeartbeats 800000
variable {b : Board} {c : Nat} {m : Move} {s i : Nat}
theorem byte {x : Nat} (h : x<64) : x.toUInt8.toNat=x :=
  Nat.mod_eq_of_lt (show x<2^8 by omega)

variable (h : Safe b m c)
include h
theorem Safe.takenWho (hs : s<64) : (Edit.taken b m)[s]!.toNat=(hit b m).who s := by
  unfold Edit.taken hit
  split
  · next ok =>
    dsimp only
    split <;>
      simp (disch := simp only [write_size,h.len]; omega) only [write_read,
        if_neg (by omega : 128+m.cap≠s),if_neg (by omega : 64+m.cap≠s),Line.remove,line,Board.who]
    all_goals split <;> rfl
  · rfl

theorem Safe.takenPos (hi : i<32) : (Edit.taken b m)[64+i]!.toNat=(hit b m).pos i := by
  unfold Edit.taken hit
  split
  · next ok =>
    have cap := (h.taken ok).1
    dsimp only
    split <;>
      simp (disch := simp only [write_size,h.len]; omega) only [write_read,
        if_neg (by omega : 128+m.cap≠64+i),if_neg (by omega : b.pos m.cap≠64+i),
        Nat.add_left_cancel_iff,Line.remove,line]
    all_goals split <;> rfl
  · rfl

theorem Safe.promRead (pay : Nat) (hs : s<96) :
    (promoted b m pay)[s]! = (moved b m)[s]! := by
  unfold promoted charged
  dsimp only
  split <;> split <;>
    simp (disch := simp only [write_size,moved_size,h.len]; omega) only [write_read,
      if_neg (by omega : 128+m.id≠s),if_neg (by omega : 96+m.id≠s)]

theorem Safe.nextWho (pay : Nat) (hs : s<64) :
    (promoted b m pay)[s]!.toNat=(next b m).who s := by
  rw [h.promRead pay (by omega)]
  simp (disch := simp only [write_size,taken_size,h.len]; omega) only [moved,write_read,
    if_neg (by omega : 64+m.id≠s),next,Line.shift,Line.put,Line.remove,h.hitPos]
  split
  · exact byte (Nat.lt_trans h.mover (by decide))
  · split
    · rfl
    · exact h.takenWho hs

theorem Safe.nextPos (pay : Nat) (hi : i<32) :
    (promoted b m pay)[64+i]!.toNat=(next b m).pos i := by
  rw [h.promRead pay (by omega)]
  have src := h.src
  have dst := h.dest
  simp (disch := simp only [write_size,taken_size,h.len]; omega) only [moved,write_read,
    if_neg (by omega : b.pos m.id≠64+i),if_neg (by omega : m.dst≠64+i),
    Nat.add_left_cancel_iff,next,Line.shift,Line.put,Line.remove]
  split
  · exact byte dst
  · exact h.takenPos hi

theorem Safe.who (pay : Nat) (hs : s<64) :
    (b.make m pay).who s=(last b m).who s := by
  rw [Board.who,(make_bytes _ _ _).1]
  unfold done last
  dsimp only
  split
  · next ok =>
    simp (disch := simp only [write_size,promoted_size,h.len]; omega) only [write_read,
      if_neg (by omega : 64+m.castle≠s),Line.shift,Line.put,Line.remove,h.rookPos ok]
    split
    · exact byte (by omega)
    · split
      · rfl
      · exact h.nextWho pay hs
  · exact h.nextWho pay hs

theorem Safe.pos (pay : Nat) (hi : i<32) :
    (b.make m pay).pos i=(last b m).pos i := by
  rw [Board.pos,(make_bytes _ _ _).1]
  unfold done last
  dsimp only
  split
  · next ok =>
    obtain ⟨live,on,_,_⟩ := (h.fort ok).2.2.2
    simp (disch := simp only [write_size,promoted_size,h.len]; omega) only [write_read,
      if_neg (by omega : b.pos m.castle≠64+i),if_neg (by omega : rookTo m.dst≠64+i),
      Nat.add_left_cancel_iff,Line.shift,Line.put,Line.remove]
    split
    · exact byte on
    · exact h.nextPos pay hi
  · exact h.nextPos pay hi

theorem Safe.posEdit (pay : Nat) (hi : i<32) :
    (b.make m pay).pos i = if m.castle=i then rookTo m.dst else
      if m.id=i then m.dst else if m.cap=i then 64 else b.pos i := by
  rw [h.pos pay hi]
  have eq : (hit b m).pos i = if m.cap=i then 64 else b.pos i := by
    unfold hit
    split
    · rfl
    · rw [if_neg (by omega : m.cap≠i)];rfl
  unfold last
  split
  · simp (config := {contextual:=true}) [next,Line.shift,Line.put,Line.remove,eq]
  · simp (config := {contextual:=true}) [next,Line.shift,Line.put,Line.remove,eq,show m.castle≠i by omega]

theorem Safe.valid (k : OK (line b)) (pay : Nat) : OK (line (b.make m pay)) := by
  have v := h.lastValid k
  constructor
  · intro j hj
    rw [line]; dsimp only; rw [h.pos pay hj]; exact v.small _ hj
  · intro j hj on
    simp only [line,h.pos pay hj] at on ⊢
    rw [h.who pay on];exact v.back _ hj on
  · intro a ha lit
    simp only [line,h.who pay ha] at lit ⊢
    rw [h.pos pay lit];exact v.there _ ha lit
  · intro a ha
    simp only [line,h.who pay ha]
    exact v.exactEmpty _ ha

theorem Safe.kind (pay : Nat) (hi : i<32) :
    (b.make m pay).kind i = if m.pr<6 ∧ m.id=i then m.pr else b.kind i := by
  have src := h.src
  have dst := h.dest
  have hm := h.mover
  have keep : (Edit.taken b m)[96+i]! =  b.idx[96+i]! := by
    unfold Edit.taken
    split
    · next cap =>
      have here := (h.taken cap).1
      dsimp only
      split <;> simp (disch := simp only [write_size,h.len];omega) only
        [write_read,if_neg (by omega : b.pos m.cap≠96+i),
        if_neg (by omega : 64+m.cap≠96+i),if_neg (by omega : 128+m.cap≠96+i)]
    · rfl
  have body : (charged b m pay)[96+i]! =  b.idx[96+i]! := by
    unfold charged; dsimp only
    split <;> simp (disch := simp only [write_size,moved_size,taken_size,h.len];omega) only
      [moved,write_read,if_neg (by omega : b.pos m.id≠96+i),
        if_neg (by omega : m.dst≠96+i),if_neg (by omega : 64+m.id≠96+i),
        if_neg (by omega : 128+m.id≠96+i),keep]
  have endo : (b.make m pay).idx[96+i]! =  (promoted b m pay)[96+i]! := by
    rw [(make_bytes _ _ _).1]; unfold done; dsimp only
    split
    · next ok =>
      obtain ⟨live,on,_,_⟩ := (h.fort ok).2.2.2
      simp (disch := simp only [write_size,promoted_size,h.len];omega) only
        [write_read,if_neg (by omega : b.pos m.castle≠96+i),
          if_neg (by omega : rookTo m.dst≠96+i),if_neg (by omega : 64+m.castle≠96+i)]
    · rfl
  rw [Board.kind,endo]
  unfold promoted;dsimp only
  split
  · next promo =>
    rw [write_read (by rw [charged_size,h.len];omega),body]
    simp only [promo,true_and,Nat.add_left_cancel_iff]
    split
    · exact byte (by omega)
    · rfl
  · next no => rw [body,if_neg (by simp [no])]; rfl

#print axioms Safe.valid
#print axioms Safe.kind
end BitSearch.Fast.Site
