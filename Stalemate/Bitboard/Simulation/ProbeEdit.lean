import Stalemate.Bitboard.Simulation.ProbeMatch
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1300000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x y : Frame} {n : Node} {v : Victim} {i s : Sq}
  {k : Kind} {cfg : Config} {t : Chess.Move} {m : BitSearch.Move}
  (h : Aligned r x n v) (ok : allowed n.p k t=true)
  (safe : Site.Safe x.b m x.c) (eq : Matched n m k t)

include h ok safe eq

theorem position (pay : Nat) (i : Sq) (hi : i∈ids) :
    (x.b.make m pay).pos (Memo.number i)=Memo.locationByte (Chess.Cpp.advance r n k t) i := by
  rw [safe.posEdit pay (Memo.number_lt i hi),Memo.locationByte]
  split
  · next castle =>
    obtain ⟨cast,org⟩ := (eq.fort i hi).mp castle
    rw [←org,(joint h.book.valid ok cast).1,eq.dest,(castle_info ok cast).2.2.1]
    cases short t <;> cases n.p.turn <;> rfl
  · next no =>
    split
    · next src =>
      rw [←(eq.source i hi).mp src,(moved h.book.valid ok).1,eq.dest]
      rfl
    · next still =>
      have e := stationary (r:=r) h.book.valid ok (mt (eq.source i hi).mpr still)
        (mt (eq.fort i hi).mpr no)
      rw [e.1, h.layout.pos i hi]
      simp only [←eq.cap _ hi]
      split <;> rfl

omit h ok safe eq in
theorem piece_bound (z : Kind) : pieceIndex z < 6 := by cases z <;> decide

theorem type_after (pay : Nat) (i : Sq) (hi : i∈ids) (s : Sq)
    (live : locate (Chess.Cpp.advance r n k t) i=some s) :
    (x.b.make m pay).kind (Memo.number i) =
      pieceIndex ((((Chess.Cpp.advance r n k t).p.board s).getD (white,.pawn)).2) := by
  rw [safe.kind pay (Memo.number_lt i hi)]
  by_cases src : m.id=Memo.number i
  · have org := (eq.source _ hi).mp src
    have dest := moved (r:=r) h.book.valid ok
    dsimp only at dest
    rw [org] at dest
    obtain rfl := Option.some.inj (live.symm.trans dest.1)
    have a := moveData ok
    have old := h.layout.kind i hi _ (loc_at h.book.valid a.1 a.2.2.1 org)
    rw [a.2.2.1] at old
    cases promo : promotes n.p.turn k t.dst <;>
      simp [src,eq.promote,promo,old,dest.2,piece_bound]
  · rw [if_neg (fun bad => src bad.2)]
    by_cases castle : m.castle=Memo.number i
    · obtain ⟨cast,org⟩ := (eq.fort _ hi).mp castle
      have dest := joint (r:=r) h.book.valid ok cast
      dsimp only at dest
      rw [org] at dest
      obtain rfl := Option.some.inj (live.symm.trans dest.1)
      have startOn : corner n.p.turn (short t) ∈ squares := by
        cases n.p.turn <;> cases short t <;> decide
      have before := (castle_info ok cast).2.2.2.1
      rw [h.layout.kind _ hi _ (loc_at h.book.valid startOn before org),before,dest.2]
    · have e := stationary (r:=r) h.book.valid ok (mt (eq.source i hi).mpr src)
        (mt (eq.fort i hi).mpr castle)
      rw [e.2 s live]
      rw [e.1] at live
      split at live
      · contradiction
      · exact h.layout.kind i hi s live

omit ok eq in
theorem bounded_after (pay : Nat) (i : Sq) (hi : i∈ids) :
    (x.b.make m pay).kind (Memo.number i)<6 := by
  rw [safe.kind pay (Memo.number_lt i hi)]
  split
  · next a => exact a.1
  · exact h.layout.bounded _ hi

#print axioms position
#print axioms type_after
end BitSearch.Correct.Physical
