import Stalemate.Bitboard.Simulation.ProbePre
import Stalemate.Bitboard.Attacks.StrikeKing
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast Flags
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim} {s : Sq}
  {p : Chess.Board} {b : BitSearch.Board} {cfg : Config} {c i j : Nat}
  {m : BitSearch.Move} {t : Chess.Move} {k : Kind}

def manAt (b : BitSearch.Board) (i : Nat) : Option Man :=
  if i<32 then some (decide (i<16),decodePiece (b.kind i)) else none

theorem decode_eq (k : Kind) : decodePiece (pieceIndex k)=k := by cases k <;> rfl
theorem encode_eq (hi : i<6) : pieceIndex (decodePiece i)=i := by
  rcases i with _|_|_|_|_|_|j <;> first | rfl | omega

theorem Aligned.man (h : Aligned r x n v) (hs : s∈squares) :
    manAt x.b (x.b.who (index s))=n.p.board s := by
  cases e : n.p.board s with
  | none => rw [h.emptySquare hs e];rfl
  | some a =>
    obtain ⟨d,k⟩ := a
    obtain ⟨mem,id,kind,col⟩ := h.atPiece hs e
    have hi : x.b.who (index s)<32 := by rw [id];exact Memo.number_lt _ mem
    have side : decide (x.b.who (index s)<16)=d := Bool.eq_iff_iff.mpr (by simpa using col)
    rw [manAt,if_pos hi,side,kind,decode_eq]

theorem render (rich : Site.Rich b c)
    (h : ∀ s∈squares, manAt b (b.who (index s))=p s) : Palette b p := by
  constructor
  · intro k s hs
    rw [←h _ hs,rich.layer _ (by cases k <;> decide) _ (square_index_bound hs)]
    generalize b.who (index s)=i
    by_cases lo : i<32
    · have eq : (decodePiece (b.kind i)=k) ↔ (b.kind i=pieceIndex k) := by
        constructor
        · intro e;rw [←e,encode_eq (rich.smallKind _ lo)]
        · intro e;rw [e,decode_eq]
      simp [manAt,Site.tag,lo,eq]
    · simp [manAt,Site.tag,lo]
  · intro d s hs
    rw [←h _ hs]
    have w := rich.white _ (square_index_bound hs)
    have z := rich.black _ (square_index_bound hs)
    cases d <;> by_cases lo : b.who (index s)<16
    all_goals
      first
      | have bound : b.who (index s)<32 := by omega
        simp [manAt,BitSearch.Board.ours,col,w,z,Site.light,Site.dark,lo,bound,
          show ¬16≤b.who (index s) by omega]
      | by_cases bound : b.who (index s)<32 <;>
        simp [manAt,BitSearch.Board.ours,col,w,z,Site.light,Site.dark,lo,bound,
          show 16≤b.who (index s) by omega]

theorem preservedMan (safe : Site.Safe b m c) (pay : Nat) (ne : m.id≠i) :
    manAt (b.make m pay) i=manAt b i := by
  unfold manAt
  by_cases small : i<32
  · simp [small,safe.kind pay small,ne]
  · simp [small]

theorem prefields {p : Pos} (pre : provisional p k t=true) :
    t.src∈squares ∧ t.dst∈squares ∧ p.board t.src=some (p.turn,k) ∧ pseudo p k t=true := by
  simp only [provisional,Bool.and_eq_true_iff,inside,decide_eq_true_eq] at pre
  exact ⟨(mem_squares _).mpr pre.1.1.1.1.1,(mem_squares _).mpr pre.1.1.1.1.2,pre.1.1.1.2,pre.2⟩

theorem preCastle {p : Pos} (pre : provisional p k t=true) (fort : isCastle k t=true) :
    k=.king ∧ t.src=(4,back p.turn) ∧ t.dst=(if short t then 6 else 2,back p.turn) ∧
    p.board (corner p.turn (short t))=some (p.turn,.rook) := by
  have hk := of_decide_eq_true (Bool.and_eq_true_iff.mp fort).1
  have q := (prefields pre).2.2.2
  have nk : k≠.pawn := by rw [hk];decide
  simp only [pseudo,if_neg nk,fort,if_true,castleOK,Bool.and_eq_true_iff,decide_eq_true_eq] at q
  exact ⟨hk,q.1.1.1.1.1.1,q.1.1.1.1.1.2,q.1.1.1.2⟩

theorem preEP {p : Pos} (pre : provisional p k t=true) (ep : takeEP p k t=true) :
    p.board (t.dst.1,t.src.2)=some (!p.turn,.pawn) ∧ (t.dst.1,t.src.2)≠t.dst := by
  obtain ⟨hk,_,empty,ne,_⟩ := of_decide_eq_true ep
  subst k
  have q := (prefields pre).2.2.2
  simp [pseudo,pawnOK,empty,ne,ep] at q
  refine ⟨q.2,?_⟩
  intro eq
  have taken := q.2
  rw [eq,empty] at taken;contradiction

#print axioms render
#print axioms prefields
#print axioms preCastle
#print axioms preEP
end BitSearch.Correct.Physical
