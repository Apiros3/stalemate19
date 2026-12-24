import Stalemate.Generation.Setup.MakeParts
namespace BitSearch.Fast.Edit
set_option maxHeartbeats 400000
variable {b : Board} {m : Move} {pay i j : Nat}

theorem taken_size (b : Board) (m : Move) : (taken b m).size=b.idx.size := by
  unfold taken
  split
  · dsimp only; split <;> simp only [write_size]
  · rfl

theorem moved_size (b : Board) (m : Move) : (moved b m).size=b.idx.size := by
  simp only [moved,write_size,taken_size]

theorem charged_size (b : Board) (m : Move) (pay : Nat) :
    (charged b m pay).size=b.idx.size := by
  unfold charged; dsimp only; split <;> simp only [write_size,moved_size]

theorem promoted_size (b : Board) (m : Move) (pay : Nat) :
    (promoted b m pay).size=b.idx.size := by
  unfold promoted; dsimp only; split <;> simp only [write_size,charged_size]

theorem make_size (b : Board) (m : Move) (pay : Nat) :
    (b.make m pay).idx.size=b.idx.size := by
  rw [(make_bytes _ _ _).1]; unfold done; dsimp only
  split <;> simp only [write_size,promoted_size]

structure FrameSafe (b : Board) (m : Move) : Prop where
  len : b.idx.size=144
  mover : m.id<32
  source : b.pos m.id<64
  dest : m.dst<64
  capture : m.cap<32 → b.pos m.cap<64
  castle : m.castle<32 → 16≤m.castle ∧ b.pos m.castle<64 ∧ rookTo m.dst<64

theorem taken_read (h : FrameSafe b m) (lo : 64≤j) (hi : j<128) :
    (taken b m)[j]! = if m.cap<32 ∧ 64+m.cap=j then 64 else b.idx[j]! := by
  unfold taken
  split
  · next cap =>
    have source := h.capture cap
    have no : b.pos m.cap ≠ j := by omega
    have tail : 128+m.cap ≠ j := by omega
    dsimp only
    split <;>
      simp (disch := simp only [write_size,h.len]; omega) only
       [write_read,if_neg no,if_neg tail,cap,true_and]
  · next no => simp [no]

theorem moved_read (h : FrameSafe b m) (lo : 64≤j) (hi : j<128) :
    (moved b m)[j]! = if 64+m.id=j then m.dst.toUInt8 else (taken b m)[j]! := by
  have src := h.source
  have dst := h.dest
  simp (disch := simp only [write_size,taken_size,h.len]; omega) only
    [moved,write_read,if_neg (by omega : b.pos m.id≠j),if_neg (by omega : m.dst≠j)]

theorem charged_read (h : FrameSafe b m) (hi : j<128) :
    (charged b m pay)[j]! = (moved b m)[j]! := by
  unfold charged; dsimp only; split
  · rw [write_read (by rw [moved_size,h.len]; omega),if_neg (by omega : 128+m.id≠j)]
  · rfl

theorem promoted_read (h : FrameSafe b m) (hi : j<128) :
    (promoted b m pay)[j]! =
      if m.pr<6 ∧ 96+m.id=j then m.pr.toUInt8 else (charged b m pay)[j]! := by
  unfold promoted; dsimp only; split
  · next promo =>
    rw [write_read (by rw [charged_size,h.len]; omega)]
    simp [promo]
  · next no => simp [no]

theorem last_read (h : FrameSafe b m) (lo : 64≤j) (hi : j<128) (slot : j<80 ∨ 96≤j) :
    (b.make m pay).idx[j]! = (promoted b m pay)[j]! := by
  rw [(make_bytes _ _ _).1]
  unfold done; dsimp only; split
  · next castle =>
    obtain ⟨i,src,dst⟩ := h.castle castle
    simp (disch := simp only [write_size,promoted_size,h.len]; omega) only
      [write_read,if_neg (by omega : b.pos m.castle≠j),if_neg (by omega : rookTo m.dst≠j),
        if_neg (by omega : 64+m.castle≠j)]
  · rfl

theorem pos (h : FrameSafe b m) (hi : i<16) (pay : Nat) :
    (b.make m pay).pos i = if m.id=i then m.dst else if m.cap=i then 64 else b.pos i := by
  have lo : 64≤64+i := by omega
  have up : 64+i<128 := by omega
  rw [Board.pos,last_read h lo up (.inl (by omega)),promoted_read h up,
    if_neg (by omega : ¬(m.pr<6 ∧ 96+m.id=64+i)),charged_read h up,
    moved_read h lo up,taken_read h lo up]
  by_cases mover : m.id=i
  · have small := h.dest
    simp [mover,Nat.toUInt8,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (show m.dst<2^8 by omega)]
  · by_cases cap : m.cap=i
    · simp [mover,cap,show i<32 by omega]
    · simp [mover,cap,Board.pos]

theorem kind (h : FrameSafe b m) (hi : i<16) (pay : Nat) :
    (b.make m pay).kind i = if m.pr<6 ∧ m.id=i then m.pr else b.kind i := by
  have lo : 64≤96+i := by omega
  have up : 96+i<128 := by omega
  have mover := h.mover
  rw [Board.kind,last_read h lo up (.inr (by omega)),promoted_read h up,charged_read h up,
    moved_read h lo up,taken_read h lo up,
    if_neg (by omega : 64+m.id≠96+i),if_neg (by omega : ¬(m.cap<32 ∧ 64+m.cap=96+i))]
  simp only [Nat.add_left_cancel_iff]
  split
  · next promo =>
    exact Nat.mod_eq_of_lt (show m.pr<2^8 by omega)
  · rfl
#print axioms pos
#print axioms kind
end BitSearch.Fast.Edit
