import Stalemate.Bitboard.Attacks.StrikeRender
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast Flags
set_option maxHeartbeats 900000
set_option maxRecDepth 17000
variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim}
  {m : BitSearch.Move} {t : Chess.Move} {k : Kind}

theorem nameOf {i : Nat} (hi : i<32) : ∃ j∈ids, i=Memo.number j := by
  have all : ∀ i∈List.range 32, ∃ j∈ids, i=Memo.number j := by decide +kernel
  exact all _ (List.mem_range.mpr hi)

theorem Aligned.approach (h : Aligned r x n v) (pre : provisional n.p k t=true)
    (eq : Matched n m k t) :
    x.b.pos m.id=index t.src ∧ x.b.kind m.id=pieceIndex k ∧
      (m.id<16 ↔ n.p.turn=true) ∧ (m.id=col n.p.turn*16+4 ↔ k=.king) := by
  obtain ⟨hs,_,occ,_⟩ := prefields pre
  obtain ⟨mem,name,kind,color⟩ := h.atPiece hs occ
  have id := (eq.source _ mem).mpr rfl
  have hi : m.id<32 := by rw [id];exact Memo.number_lt _ mem
  have who := name.trans id.symm
  rw [who] at kind color
  refine ⟨?_,kind,color,?_⟩
  · rw [←who]
    exact h.whole.ok.there _ (square_index_bound hs) (by simp only [Site.line,who];exact hi)
  · constructor
    · intro e
      have known := h.whole.kingKind (side n.p.turn)
      have kEq : col n.p.turn*16+4=kingId (col n.p.turn) := by unfold kingId;omega
      rw [e,kEq,known] at kind
      cases k <;> first | rfl | contradiction
    · intro king
      subst k
      rw [id,royal_id h.book.valid occ]
      cases n.p.turn <;> rfl

theorem Aligned.promoted (h : Aligned r x n v) (pre : provisional n.p k t=true)
    (eq : Matched n m k t) (safe : Site.Safe x.b m x.c) (pay : Nat) :
    manAt (x.b.make m pay) m.id =
      some (n.p.turn,if promotes n.p.turn k t.dst then t.promote else k) := by
  obtain ⟨_,kind,color,_⟩ := h.approach pre eq
  have side : decide (m.id<16)=n.p.turn := Bool.eq_iff_iff.mpr (by simpa using color)
  have small : pieceIndex t.promote<6 := by cases t.promote <;> decide
  rw [manAt,if_pos safe.mover,safe.kind pay safe.mover,side,kind,eq.promote]
  cases e : promotes n.p.turn k t.dst <;> simp [decode_eq,small]

theorem Aligned.victimPos (h : Aligned r x n v) (eq : Matched n m k t) (taken : m.cap<32) :
    x.b.pos m.cap=index (victim n.p k t) := by
  obtain ⟨i,mem,name⟩ := nameOf taken
  rw [name,h.layout.pos _ mem,Memo.locationByte,(eq.cap i mem).mp name]
  rfl

theorem Aligned.knownEP (h : Aligned r x n v) (pre : provisional n.p k t=true)
    (eq : Matched n m k t) (ep : takeEP n.p k t=true) : m.cap<32 := by
  obtain ⟨victim,_⟩ := preEP pre ep
  have inside := h.onBoard victim
  obtain ⟨mem,_,_,_⟩ := h.atPiece inside victim
  have loc := loc_at (n:=n) h.book.valid inside victim rfl
  have name := (eq.cap _ mem).mpr (by rw [Chess.Ledger.victim,if_pos ep];exact loc)
  rw [name];exact Memo.number_lt _ mem

theorem Aligned.fortIndex (h : Aligned r x n v) (pre : provisional n.p k t=true)
    (eq : Matched n m k t) (fort : isCastle k t=true) :
    m.castle<32 ∧ x.b.pos m.castle=index (corner n.p.turn (short t)) ∧
      rookTo m.dst=index (transit n.p.turn (short t)) ∧
      manAt x.b m.castle=some (n.p.turn,.rook) := by
  obtain ⟨_,_,dest,occ⟩ := preCastle pre fort
  have inside := h.onBoard occ
  obtain ⟨mem,name,_,_⟩ := h.atPiece inside occ
  have id := (eq.fort _ mem).mpr ⟨fort,rfl⟩
  have hi : m.castle<32 := by rw [id];exact Memo.number_lt _ mem
  have who := name.trans id.symm
  refine ⟨hi,?_,?_,?_⟩
  · rw [←who]
    exact h.whole.ok.there _ (square_index_bound inside) (by simp only [Site.line,who];exact hi)
  · rw [eq.dest,dest]
    cases n.p.turn <;> cases short t <;> rfl
  · rw [←who,h.man inside,occ]

theorem Matched.noCastle (eq : Matched n m k t) (no : ¬isCastle k t=true) : ¬m.castle<32 := by
  intro castle
  obtain ⟨i,mem,name⟩ := nameOf castle
  exact no ((eq.fort i mem).mp name).1

#print axioms Aligned.approach
#print axioms Aligned.promoted
#print axioms Aligned.fortIndex
#print axioms Aligned.knownEP
end BitSearch.Correct.Physical
