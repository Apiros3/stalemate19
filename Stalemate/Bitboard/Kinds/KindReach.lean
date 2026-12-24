import Stalemate.Bitboard.Simulation.ProbePath
import Stalemate.Bitboard.Identity.IdentityOwed
import Stalemate.Bitboard.Kinds.KindMasks
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast Flags Chess.Groups
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim} {cfg : Config}

theorem History.layers (p : History cfg r x n) (geo : cfg.g=BitSearch.geometry) :
    Site.Rich x.b x.c ∧ (x.c=0 ∨ x.c=1) := by
  have tables : Site.grid cfg.g = true := geo.symm ▸ Site.Table.checked
  induction p with
  | start c w a _ _ =>
    refine ⟨Site.initial_all _,?_⟩
    cases c <;> simp [initial]
  | push pre _ _ issue played _ ih =>
    have move := ih.1.update ih.2 tables issue
    rw [(turn_next played).1]
    rcases (attempt_board ih.2 played).1 with eq|⟨_,eq⟩ <;> rw [eq] <;>
      exact ⟨move _,by have alt := ih.2;omega⟩

theorem History.masks (p : History cfg r x n) (geo : cfg.g=BitSearch.geometry) :
    Site.Rich x.b x.c := (p.layers geo).1

structure Palette (b : BitSearch.Board) (p : Chess.Board) : Prop where
  piece : ∀ (k : Kind) (s : Sq), s∈squares →
    bit (Site.view b (pieceIndex k)) (index s) = (p s).any (fun z => decide (z.2=k))
  color : ∀ (d : Side) (s : Sq), s∈squares →
    bit (b.ours (col d)) (index s) = (p s).any (fun z => decide (z.1=d))

theorem Aligned.palette (h : Aligned r x n v) (rich : Site.Rich x.b x.c) :
    Palette x.b n.p.board := by
  constructor
  · intro k s hs
    rw [rich.layer _ (by cases k <;> decide) _ (square_index_bound hs),Site.tag]
    cases e : n.p.board s with
    | none => rw [h.emptySquare hs e];rfl
    | some a =>
      obtain ⟨d,k'⟩ := a
      obtain ⟨mem,name,kind,_⟩ := h.atPiece hs e
      have lt : x.b.who (index s)<32 := by rw [name];exact Memo.number_lt _ mem
      rw [kind]
      simp only [lt,true_and]
      cases k <;> cases k' <;> rfl
  · intro d s hs
    rw [h.owners d hs]
    cases e : n.p.board s with
    | none => simp [Groups.owns,e]
    | some a => simp [Groups.owns,e];cases a;rename_i d2 k;cases d <;> cases d2 <;> rfl

#print axioms History.masks
#print axioms Aligned.palette
end BitSearch.Correct.Physical
