import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Moves.ProbeCan
import Stalemate.Bitboard.Moves.ProbeDouble
import Stalemate.Bitboard.Attacks.StrikeMath
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim}
  {cfg : Config} {s t : Sq} {p : Pos} {k : Kind} {m : Chess.Move}

theorem pawn_capture (path : History cfg r x n) (h : Aligned r x n v)
    (_geo : cfg.g=BitSearch.geometry) {s t : Sq} (_hs : s∈squares) (ht : t∈squares)
    (own : n.p.board s=some (n.p.turn,.pawn)) (_land : canLand n.p t=true) (z : Kind)
    (ok : pawnOK n.p ⟨s,t,z⟩=true) :
    index (victim n.p .pawn ⟨s,t,z⟩) =
      (if index t==x.b.ep then (index t ^^^ 8) else index t) := by
  by_cases e : n.p.ep=some t
  · have ep := (epTarget h ht).mpr e
    obtain ⟨cap,sq⟩ := epCapture path ht own z ok e
    simp [victim,cap,ep,sq]
  · have ne := mt (epTarget h ht).mp e
    simp [victim,takeEP,e,Ne.symm ne]

theorem near_clear (b : Chess.Board) (d : Side) (nr : nextRank d s.2 t.2=true)
    (_small : s.1=t.1 ∨ Chess.one s.1 t.1=true) : Chess.clear b s t=true := by
  apply List.all_eq_true.mpr
  intro u _
  have no : between s t u=false := by
    apply decide_eq_false
    intro bad
    unfold mid at bad
    cases d <;> simp [nextRank] at nr <;> arith
  simp [no]

theorem double_clear (b : Chess.Board) (d : Side) (hs : s∈squares) (same : s.1=t.1)
    (fromHome : s.2=home d) (tw : nextRank d (front d) t.2=true) :
    Chess.clear b s t=true ↔ b (s.1,front d)=none := by
  have pt : (s.1,front d)∈squares :=
    (mem_squares _).mpr ⟨((mem_squares _).mp hs).1, by change front d<8; cases d <;> decide⟩
  have midpt (u : Sq) : between s t u=true ↔ u=(s.1,front d) := by
    cases d <;> simp [nextRank,between,mid,home,front,Prod.ext_iff] at fromHome tw ⊢ <;> arith
  constructor
  · intro h
    have := List.all_eq_true.mp h _ pt
    simpa [(midpt _).mpr rfl] using this
  · intro empty
    apply List.all_eq_true.mpr
    intro u _
    by_cases eq : u=(s.1,front d)
    · subst u; simp [empty]
    · simp [Bool.eq_false_iff.mpr (mt (midpt u).mp eq)]

theorem push_eq (hs : s∈squares) (same : s.1=t.1) :
    (((nextRank p.turn s.2 t.2 || (decide (s.2=home p.turn) &&
         nextRank p.turn (front p.turn) t.2)) && (p.board t).isNone) &&
         Chess.clear p.board s t) =
    (decide (p.board t=none) && (nextRank p.turn s.2 t.2 ||
       (decide (s.2=home p.turn ∧ p.board (s.1,front p.turn)=none) &&
        nextRank p.turn (front p.turn) t.2))) := by
  cases f : nextRank p.turn s.2 t.2
  · by_cases fr : s.2=home p.turn
    · cases step : nextRank p.turn (front p.turn) t.2
      · simp
      · apply Bool.eq_iff_iff.mpr
        simp [fr,double_clear _ _ hs same fr step,and_comm]
    · simp [fr]
  · simp [near_clear _ _ f (.inl same)]; cases p.board t <;> rfl

theorem hit_eq (path : History cfg r x n) (ne : s.1≠t.1) (z : Kind) :
    ((nextRank n.p.turn s.2 t.2 && Chess.one s.1 t.1 &&
       ((n.p.board t).isSome || decide (n.p.ep=some t))) && Chess.clear n.p.board s t) =
       pawnOK n.p ⟨s,t,z⟩ := by
  simp only [pawnOK,ne,if_false]
  cases step : nextRank n.p.turn s.2 t.2 <;> cases file : Chess.one s.1 t.1
  all_goals try rfl
  rw [near_clear _ _ step (.inr file)]
  by_cases ep : n.p.ep=some t
  · obtain ⟨rank,empty,op⟩ := path.ep_fact ep
    have ranks : s.2=(if n.p.turn then 4 else 3) := by
      cases turn : n.p.turn <;> simp [turn,front,nextRank] at rank step ⊢ <;> arith
    simp [takeEP,ep,empty,ne,ranks,op]
  · simp [takeEP,ep]

#print axioms pawn_capture
end BitSearch.Correct.Physical
