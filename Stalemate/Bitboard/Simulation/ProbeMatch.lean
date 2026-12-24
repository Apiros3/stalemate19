import Stalemate.Bitboard.Simulation.ProbeMotion
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast

structure Matched (n : Node) (m : BitSearch.Move) (k : Kind) (t : Chess.Move) : Prop where
  dest : m.dst=index t.dst
  source : ∀ i ∈ ids, m.id=Memo.number i ↔ (n.l t.src).origin=i
  fort : ∀ i ∈ ids, m.castle=Memo.number i ↔ isCastle k t=true ∧ (n.l (corner n.p.turn (short t))).origin=i
  cap : ∀ i ∈ ids, m.cap=Memo.number i ↔ locate n i=some (victim n.p k t)
  promote : m.pr=if promotes n.p.turn k t.dst then pieceIndex t.promote else 6

end BitSearch.Correct.Physical
