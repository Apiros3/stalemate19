import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Simulation.ProbeMatch
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 850000
set_option maxRecDepth 25000

variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim}
  {k : Kind} {m : BitSearch.Move} {t : Chess.Move}

theorem Aligned.sourceData (h : Aligned r x n v) (ok : allowed n.p k t=true)
    (safe : Site.Safe x.b m x.c) (eq : Matched n m k t) :
    x.b.pos m.id=index t.src ∧ x.b.kind m.id=pieceIndex k := by
  have names : ∀ j ∈ List.range 32, ∃ i ∈ ids, Memo.number i=j := by decide +kernel
  obtain ⟨i,mem,tag⟩ := names _ (List.mem_range.mpr safe.mover)
  obtain ⟨hs,_,src,_⟩ := moveData ok
  have loc := loc_at (n:=n) h.book.valid hs src ((eq.source _ mem).mp tag.symm)
  rw [←tag,h.layout.pos _ mem,h.layout.kind _ mem _ loc,Memo.locationByte,loc,src]
  exact ⟨rfl,rfl⟩

theorem pawn_ranks (ok : allowed n.p .pawn t=true) :
    (index t.src+16=index t.dst ∨ index t.dst+16=index t.src ↔ two t.src.2 t.dst.2=true) ∧
    (two t.src.2 t.dst.2=true →
      (index t.src+index t.dst)/2=index (t.src.1,front n.p.turn)) := by
  have a := (mem_squares t.src).mp (moveData ok).1
  have b := (mem_squares t.dst).mp (moveData ok).2.1
  have p : pawnOK n.p t=true := by
    simp only [allowed,Bool.and_eq_true,pseudo,if_true] at ok
    exact ok.1.2
  simp only [two,decide_eq_true_eq,index]
  simp only [pawnOK] at p
  cases turn : n.p.turn <;>
    simp [turn,one,nextRank,home,front] at p ⊢ <;>
    split at p <;> arith

theorem Aligned.epStep (h : Aligned r x n v) (ok : allowed n.p k t=true)
    (safe : Site.Safe x.b m x.c) (eq : Matched n m k t) (pay : Nat) :
    (x.b.make m pay).ep =
      ((Chess.Cpp.advance r n k t).p.ep.map index).getD 64 := by
  obtain ⟨src,z⟩ := h.sourceData ok safe eq
  rw [safe.after h.whole pay,Site.Paint.afterEP]
  simp only [src,z,eq.dest,Chess.Cpp.advance,after,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true]
  cases k with
  | pawn =>
    obtain ⟨same,step⟩ := pawn_ranks ok
    simp only [pieceIndex,same,true_and]
    split
    · next high => exact step high
    · rfl
  | _ => rfl

#print axioms Aligned.sourceData
#print axioms Aligned.epStep
end BitSearch.Correct.Physical
