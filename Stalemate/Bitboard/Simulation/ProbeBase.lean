import Stalemate.Bitboard.Loader.ProbeCastles
import Stalemate.Bitboard.Identity.IdentityOwed
import Stalemate.Bitboard.Engine.StreamProof
namespace BitSearch.Correct.Physical
open BitSearch.Fast Chess.Groups
set_option maxHeartbeats 400000
set_option maxRecDepth 11000

def occupancy (b : Board) (c : Nat) := b.ours c ||| b.ours (1-c)

def shots (b : Board) (g : Geo) (c : Nat) (dst : U) (a : Nat) :=
  let cand := candid b g c (occupancy b c) (b.ours (1-c) ||| b.epBit) a
  cand &&& (dst &&& (~~~(b.ours c ||| b.ki)))

def unobstructed (b : Board) (g : Geo) (c a t : Nat) :=
  g.between[a*64+t]! &&& occupancy b c == 0

def ascends (b : Board) (a t : Nat) := b.kind (b.who a)==5 && (t<8 || t≥56)

def regularMove (b : Board) (a t p : Nat) : Move :=
  ⟨b.who a,t,regCap b a t,p,32⟩

def prints (b : Board) (a t : Nat) :=
  (if ascends b a t then [3,0,2,1] else [6]).map (regularMove b a t)

def atTarget (b : Board) (g : Geo) (c : Nat) (dst : U) (a t : Nat) :=
  if bit (shots b g c dst a) t && unobstructed b g c a t then prints b a t else []

def atSource (b : Board) (g : Geo) (c : Nat) (src dst : U) (a : Nat) :=
  if bit (b.ours c &&& src) a then
    bits.flatMap fun t => atTarget b g c dst a (Chess.Cpp.index t)
  else []

def regularMoves (b : Board) (g : Geo) (c : Nat) (src dst : U) :=
  bits.flatMap fun s => atSource b g c src dst (Chess.Cpp.index s)

end BitSearch.Correct.Physical
