import Stalemate.Bitboard.Board.LineBytes
/-! The 16 victim counters follow the same identity indexing as the
    two inverse byte tables. The price update is an 8-bit addition. -/
namespace BitSearch.Fast.Site
open Edit
set_option maxHeartbeats 800000
variable {b : Board} {c : Nat} {m : Move} {i : Nat}

theorem Safe.paid (h : Safe b m c) (pay : Nat) (hi : i<16) :
    (b.make m pay).paid i = if m.id=i ∧ pay=1 then (b.paid i+1)%256
      else if m.cap=i then 0 else b.paid i := by
  have src := h.src
  have dst := h.dest
  have hm := h.mover
  have a : (Edit.taken b m)[128+i]! = if m.cap=i then 0 else b.idx[128+i]! := by
    unfold Edit.taken
    split
    · next cap =>
      have live := (h.taken cap).1
      dsimp only
      split
      · simp (disch := simp only [write_size,h.len];omega) only
          [write_read,if_neg (by omega : 64+m.cap≠128+i),if_neg (by omega : b.pos m.cap≠128+i),
           Nat.add_left_cancel_iff]
      · simp (disch := simp only [write_size,h.len];omega) only
          [write_read,if_neg (by omega : 64+m.cap≠128+i),if_neg (by omega : b.pos m.cap≠128+i),
           if_neg (by omega : m.cap≠i)]
    · simp [show m.cap≠i by omega]
  have e : (moved b m)[128+i]! = if m.cap=i then 0 else b.idx[128+i]! := by
    simp (disch := simp only [write_size,taken_size,h.len];omega) only
      [moved,write_read,if_neg (by omega : b.pos m.id≠128+i),
       if_neg (by omega : m.dst≠128+i),if_neg (by omega : 64+m.id≠128+i),a]
  have ch : (promoted b m pay)[128+i]! = (charged b m pay)[128+i]! := by
    unfold promoted;dsimp only
    split
    · rw [write_read (by rw [charged_size,h.len];omega),if_neg (by omega : 96+m.id≠128+i)]
    · rfl
  have endo : (b.make m pay).idx[128+i]! = (promoted b m pay)[128+i]! := by
    rw [(make_bytes _ _ _).1]; unfold done; dsimp only
    split
    · next ok =>
      obtain ⟨live,on,_,_⟩ := (h.fort ok).2.2.2
      simp (disch := simp only [write_size,promoted_size,h.len];omega) only
        [write_read,if_neg (by omega : b.pos m.castle≠128+i),
          if_neg (by omega : rookTo m.dst≠128+i),if_neg (by omega : 64+m.castle≠128+i)]
    · rfl
  rw [Board.paid,endo,ch]
  unfold charged;dsimp only
  by_cases one : pay=1
  · simp only [one,beq_self_eq_true,if_true,and_true]
    rw [write_read (by rw [moved_size,h.len];omega)]
    simp only [Nat.add_left_cancel_iff]
    split
    · next id =>
      have ne : m.cap≠i := by
        intro q
        exact (h.taken (by omega)).2.1 (q.trans id.symm)
      rw [id,e,if_neg ne]
      exact UInt8.toNat_add ..
    · rw [e];split <;> rfl
  · simp only [beq_iff_eq,one,if_false,and_false,e]
    split <;> rfl

#print axioms Safe.paid
end BitSearch.Fast.Site
