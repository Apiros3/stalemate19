import Stalemate.Bitboard.Simulation.ProbePath
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast

def provisional (p : Pos) (k : Kind) (m : Chess.Move) :=
  inside m.src && inside m.dst && decide (p.board m.src = some (p.turn,k)) &&
  canLand p m.dst &&
  (if promotes p.turn k m.dst then decide (m.promote ≠ .pawn ∧ m.promote ≠ .king)
    else decide (m.promote=Kind.queen)) && pseudo p k m

def stage (n : Node) (src dst : U) (t : Chess.Move) :=
  bit src (index t.src) && bit dst (index t.dst) &&
    provisional n.p (asKind n.p t.src) t

def subsetMoves (n : Node) (src dst : U) (castle : Bool) :=
  ((offers n.p).filter (stage n src dst)).filter fun t =>
    isCastle (asKind n.p t.src) t == castle

def Mirrors (g : Geo) (x : Frame) (n : Node) (m : BitSearch.Move) (t : Chess.Move) :=
  Issued g x.b x.c m ∧ Matched n m (asKind n.p t.src) t

end BitSearch.Correct.Physical
