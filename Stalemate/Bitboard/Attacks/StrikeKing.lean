import Stalemate.Bitboard.Kinds.KindReach
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast Flags
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim} {s : Sq} {m : Man}

theorem Aligned.onBoard (h : Aligned r x n v) (occ : n.p.board s=some m) : s∈squares := by
  have j := h.book.valid.path _ _ occ
  generalize n.l s=l at j
  cases j with
  | initial home =>
    have bounds : ∀ i ∈ ids, i∈squares := by decide +kernel
    exact bounds _ (occupiedName home).1
  | moved _ ok =>
    simp only [allowed,Bool.and_eq_true,inside,decide_eq_true_eq] at ok
    exact (mem_squares _).mpr ok.1.1.1.1.1.2
  | @joint c sh label _ => cases c <;> cases sh <;> decide

theorem Aligned.kingAt (h : Aligned r x n v) (d : Side) :
    x.b.pos (col d*16+4)=index (n.p.royal d) ∧ n.p.royal d∈squares := by
  have occ := h.book.royals d
  have hs := h.onBoard occ
  obtain ⟨mem,name,_,_⟩ := h.atPiece hs occ
  have on := square_index_bound hs
  have pos : x.b.pos (x.b.who (index (n.p.royal d)))=index (n.p.royal d) :=
    h.whole.ok.there _ on (by simp only [Site.line,name];exact Memo.number_lt _ mem)
  rw [name,royal_id h.book.valid occ] at pos
  refine ⟨?_,hs⟩
  rw [←show Memo.number (4,back d)=col d*16+4 by cases d <;> rfl]
  exact pos

#print axioms Aligned.kingAt
end BitSearch.Correct.Physical
