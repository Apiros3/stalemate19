import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Simulation.ProbeBase
import Stalemate.Bitboard.Simulation.ProbeEnumerate
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger Chess.Groups BitSearch.Fast
set_option maxHeartbeats 900000
set_option maxRecDepth 34000

def motion (p : Pos) (k : Kind) (s t : Sq) :=
  if k=.pawn then pawnOK p ⟨s,t,.queen⟩ else attacks p.board p.turn k s t

variable {p : Pos} {k : Kind} {s t : Sq} {z : Kind} {n : Node} {src dst : U}

theorem no_joint (go : motion p k s t=true) (z : Kind) :
    isCastle k ⟨s,t,z⟩ = false := by
  by_cases king : k=.king
  · subst k
    simp [motion,attacks,near,two,Chess.one] at go
    simp [isCastle,two];arith
  · simp [isCastle,king]

theorem yes_motion (go : motion p k s t=true) (z : Kind) :
    pseudo p k ⟨s,t,z⟩=true := by
  rw [pseudo,no_joint go]
  exact go

theorem motion_iff (p : Pos) (k : Kind) (s t : Sq) (z : Kind) :
    (pseudo p k ⟨s,t,z⟩ && !isCastle k ⟨s,t,z⟩) = motion p k s t := by
  cases joint : isCastle k ⟨s,t,z⟩ with
  | true =>
    have nope : motion p k s t ≠ true := fun yes => by
      rw [no_joint yes] at joint;contradiction
    simp [nope]
  | false =>
    rw [pseudo,joint]
    simp only [Bool.false_eq_true,if_false,Bool.not_false,Bool.and_true]
    rfl

theorem ascends_iff (hs : s∈squares) (ht : t∈squares) (go : motion p k s t=true) :
    (pieceIndex k == 5 && (index t < 8 || index t ≥ 56)) = promotes p.turn k t := by
  by_cases pawn : k=.pawn
  · subst k
    have src := (mem_squares _).mp hs
    have dst := (mem_squares _).mp ht
    have ok : pawnOK p ⟨s,t,.queen⟩=true := go
    apply Bool.eq_iff_iff.mpr
    unfold pawnOK at ok
    cases side : p.turn <;> simp [promotes,side,back,pieceIndex,index,home,front,nextRank] at ok ⊢ <;>
      split at ok <;> arith
  · have bound : pieceIndex k ≠ 5 := by cases k <;> simp_all [pieceIndex]
    simp [bound,promotes,pawn]

def logicalShot (n : Node) (src dst : U) (s t : Sq) :=
  bit src (index s) && bit dst (index t) && canLand n.p t && motion n.p (asKind n.p s) s t

theorem physical_filter (hs : s∈squares) (ht : t∈squares) (own : owns n.p n.p.turn s=true)
    (hz : z∈promoteList n.p.turn (asKind n.p s) t) :
    regularFilter n src dst ⟨s,t,z⟩ = logicalShot n src dst s t := by
  have board := own_has_kind own
  have srcIn : inside s=true := decide_eq_true ((mem_squares _).mp hs)
  have dstIn : inside t=true := decide_eq_true ((mem_squares _).mp ht)
  simp only [regularFilter,stage,provisional,srcIn,dstIn,board,promoting_ok hz,decide_true,
    Bool.true_and,Bool.and_true,Bool.and_assoc,motion_iff,logicalShot]

theorem rowTarget_eq (hs : s∈squares) (ht : t∈squares) (own : owns n.p n.p.turn s=true)
    (src dst : U) :
    rowTarget n src dst s t = if logicalShot n src dst s t then basicList n.p s t else [] := by
  have e : rowTarget n src dst s t =
      (basicList n.p s t).filter (fun _ => logicalShot n src dst s t) := by
    apply List.filter_congr
    intro u member
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp member
    exact physical_filter hs ht own hz
  rw [e]
  generalize basicList n.p s t = xs
  cases logicalShot n src dst s t <;> induction xs <;>
    simp only [List.filter_nil, List.filter_cons, Bool.false_eq_true, if_true, if_false, *]

#print axioms rowTarget_eq
end BitSearch.Correct.Physical
