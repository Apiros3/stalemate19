import Stalemate.Bitboard.Simulation.ProbeEdit
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim}
  {k : Kind} {t : Chess.Move} {m : BitSearch.Move}
  (h : Aligned r x n v) (ok : allowed n.p k t=true)
  (safe : Site.Safe x.b m x.c) (eq : Matched n m k t)

include h ok safe eq

theorem debit (i : Sq) (hi : i∈origins) :
    (x.b.make m (consumes r.tg n.p n.l k t)).paid (index i)=
      movedDigit (Chess.Cpp.advance r n k t) (tick r n v k t) i := by
  have id := origin_id hi
  have lt := Memo.number_lt i id
  rw [safe.paid _ (Memo.white_lt _ hi),h.layout.paid i hi,←num_white hi]
  unfold movedDigit tick
  by_cases src : m.id=Memo.number i
  · have orig := (eq.source i id).mp src
    have old := moveData ok
    have startLoc := loc_at (n:=n) h.book.valid old.1 old.2.2.1 orig
    have dest := (moved (r:=r) h.book.valid ok).1
    rw [orig] at dest
    have noCap : m.cap≠Memo.number i := by
      intro cap
      have hit := (safe.taken (cap.symm ▸ lt)).2.1
      exact hit (cap.trans src.symm)
    have paidLim := h.book.budget i
    have pay : consumes r.tg n.p n.l k t=1 ∨ consumes r.tg n.p n.l k t=0 := by
      unfold consumes;split <;> simp
    rcases pay with yes|no
    · simp [yes,startLoc,dest,src,orig,Nat.mod_eq_of_lt (by omega : v i + 1 < 256)]
    · simp [no,startLoc,dest,src,orig,noCap]
  · have still := mt (eq.source i id).mpr src
    simp only [src,false_and,if_false,Ne.symm still]
    by_cases castle : m.castle=Memo.number i
    · obtain ⟨cast,org⟩ := (eq.fort _ id).mp castle
      have dest := (joint (r:=r) h.book.valid ok cast).1
      rw [org] at dest
      have startOn : corner n.p.turn (short t) ∈ squares := by
        cases n.p.turn <;> cases short t <;> decide
      have old := loc_at (n:=n) h.book.valid startOn (castle_info ok cast).2.2.2.1 org
      have noCap := (safe.fort (castle.symm ▸ lt)).1
      simp [old,dest,noCap,show 32 ≠ Memo.number i by omega]
    · have e := stationary (r:=r) h.book.valid ok still (mt (eq.fort i id).mpr castle)
      rw [e.1]
      simp only [←eq.cap _ id]
      split <;> simp

#print axioms debit
end BitSearch.Correct.Physical
