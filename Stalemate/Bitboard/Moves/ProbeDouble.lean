import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Simulation.ProbeMasks
import Stalemate.Bitboard.Kinds.KindReach
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim}
  {cfg : Config} {s t : Sq} {p : Pos} {k : Kind} {m : Chess.Move}

def LastDouble (p : Pos) (t : Sq) :=
  t.2=front (!p.turn) ∧ p.board t=none ∧
    p.board (t.1,if p.turn then 4 else 3)=some (!p.turn,.pawn)

theorem last_after (ok : allowed p k m=true) (ep : (after p k m).ep=some t) :
    LastDouble (after p k m) t := by
  simp only [after] at ep
  split at ep <;> try contradiction
  next event =>
    obtain ⟨rfl,tw⟩ := event
    have eq := Option.some.inj ep
    subst t
    simp only [allowed,Bool.and_eq_true] at ok
    have moves := ok.1.2
    simp only [pseudo,if_true,pawnOK] at moves
    simp only [two,decide_eq_true_eq] at tw
    have jump : m.src.1=m.dst.1 ∧ m.src.2=home p.turn ∧
        m.dst.2=(if p.turn then 3 else 4) ∧ p.board (m.src.1,front p.turn)=none := by
      cases turn : p.turn <;> rw [turn] at moves <;>
        split at moves <;>
        simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,nextRank,
          home,front,Bool.false_eq_true,if_false,if_true] at moves ⊢ <;>
        first | arith | exact ⟨by arith,by arith,by arith,moves.2.resolve_left (by arith) |>.1.2⟩
    obtain ⟨file,src,dest,empty⟩ := jump
    have d : m.dst=(m.src.1,if p.turn then 3 else 4) := Prod.ext file.symm dest
    have ne : (m.src.1,front p.turn) ≠ m.src := by
      intro e
      have := congrArg Prod.snd e
      cases turn : p.turn <;> simp [turn,front,home] at this src <;> arith
    cases turn : p.turn <;>
      simp [LastDouble,after,isCastle,takeEP,d,promotes,turn,front,back,shift] at empty ne ⊢ <;> simp [empty,ne]

theorem History.ep_fact (path : History cfg r x n) (ep : n.p.ep=some t) : LastDouble n.p t := by
  cases path with
  | start => contradiction
  | push _ _ member _ _ _ => exact last_after (child_allowed member) ep

theorem epCapture (path : History cfg r x n) (ht : t ∈ squares)
    (own : n.p.board s=some (n.p.turn,.pawn)) (z : Kind)
    (ok : pawnOK n.p ⟨s,t,z⟩=true) (ep : n.p.ep=some t) :
    takeEP n.p .pawn ⟨s,t,z⟩=true ∧ index (t.1,s.2)=(index t ^^^ 8) := by
  obtain ⟨rank,empty,op⟩ := path.ep_fact ep
  have ranks : s.2=(if n.p.turn then 4 else 3) := by
    simp only [pawnOK] at ok
    cases turn : n.p.turn <;> rw [turn] at ok rank <;>
      split at ok <;> simp [front,nextRank,home] at rank ok ⊢ <;> arith
  have ne : s.1 ≠ t.1 := by
    intro f
    rw [←f,←ranks,own] at op
    cases d : n.p.turn <;> simp [d] at op
  refine ⟨by simp [takeEP,ne,ep,empty,ranks],?_⟩
  have small := (mem_squares _).mp ht
  have key : ∀ a ∈ List.range 8, ∀ d : Bool,
      index (a,if d then 4 else 3) = (index (a,front (!d)) ^^^ 8) := by decide +kernel
  exact (congrArg (fun u => index (t.1,u)) ranks).trans
    ((key t.1 (List.mem_range.mpr small.1) n.p.turn).trans
      (by rw [←rank]))
end BitSearch.Correct.Physical
