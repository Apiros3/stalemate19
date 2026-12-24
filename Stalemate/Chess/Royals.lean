import Stalemate.Chess.Geometry

namespace Chess
open Kind

/-- Both recorded king squares contain the corresponding kings. -/
def Royals (p : Pos) : Prop := ∀ c, p.board (p.royal c) = some (c, king)

theorem royals_start : Royals start := by
  intro c
  cases c <;> rfl

private theorem castle_no_royal {p : Pos} {m : Move} {k : Kind} (r : Royals p)
    (castle : isCastle k m = true) (ps : pseudo p k m = true) (c : Side) :
    (after p k m).royal c ≠ transit p.turn (short m) ∧
    (after p k m).royal c ≠ corner p.turn (short m) := by
  have king_move := of_decide_eq_true ((Bool.and_eq_true ..).mp castle).1
  have np : k ≠ pawn := by simp [king_move]
  have hc : castleOK p m = true := by simpa [pseudo,np,castle] using ps
  simp only [castleOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨src,dst⟩,_⟩,rook_at⟩,clr⟩,_⟩,_⟩ := hc
  have int : between m.src (corner p.turn (short m)) (transit p.turn (short m)) = true := by
    rw [src]
    cases p.turn <;> cases short m <;> decide
  have valid : transit p.turn (short m) ∈ squares := by
    cases p.turn <;> cases short m <;> decide
  have free := (clear_iff ..).mp clr _ valid int
  simp only [after]
  split
  · rw [dst]
    cases short m <;> simp [corner,transit]
  · constructor
    · intro e
      have h := r c
      rw [e,free] at h
      contradiction
    · intro e
      have h := r c
      rw [e,rook_at] at h
      simp at h

private theorem ep_no_royal {p : Pos} {m : Move} {k : Kind} (r : Royals p)
    (ep : takeEP p k m = true) (ps : pseudo p k m = true) (c : Side) :
    (after p k m).royal c ≠ (m.dst.1,m.src.2) := by
  obtain ⟨hk,_,empty,ne,_⟩ := of_decide_eq_true ep
  subst k
  have victim : p.board (m.dst.1,m.src.2) = some (!p.turn,pawn) := by
    simp [pseudo,pawnOK,empty,ne,ep] at ps
    exact ps.2
  simp only [after]
  intro e
  have h := r c
  simp at e
  rw [e,victim] at h
  simp at h

theorem royals_after {p : Pos} {m : Move} {k : Kind} (r : Royals p)
    (h : allowed p k m = true) : Royals (after p k m) := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨_,src⟩,land⟩,_⟩,ps⟩,_⟩ := h
  intro c
  have ordinary : shift p.board m.src m.dst
      (p.turn, if promotes p.turn k m.dst then m.promote else k)
      ((after p k m).royal c) = some (c,king) := by
    simp only [after]
    by_cases h : c = p.turn ∧ k = king
    · simp [shift,promotes,h.1,h.2]
    · rw [if_neg h]
      have source : p.royal c ≠ m.src := by
        intro e
        have atKing := r c
        rw [e,src] at atKing
        simp only [Option.some.injEq,Prod.mk.injEq] at atKing
        exact h ⟨atKing.1.symm,atKing.2⟩
      have dest : p.royal c ≠ m.dst := by
        intro e
        rw [←e] at land
        simp [canLand,r c] at land
      simp [shift,source,dest,r c]
  by_cases castle : isCastle k m = true
  · obtain ⟨ht,ha⟩ := castle_no_royal r castle ps c
    unfold after at ht ha ordinary ⊢
    simp only [castle,if_true] at ordinary ht ha ⊢
    unfold shift
    rw [if_neg ht, if_neg ha]
    exact ordinary
  by_cases ep : takeEP p k m = true
  · have he := ep_no_royal r ep ps c
    unfold after at he ordinary ⊢
    simp only [if_neg castle,ep,if_true] at he ordinary ⊢
    rw [if_neg he]
    exact ordinary
  · unfold after at ordinary ⊢
    simp only [if_neg castle,if_neg ep]
    exact ordinary

theorem royals_of_play {ms : List Move} {p q : Pos} (r : Royals p)
    (h : play p ms = some q) : Royals q := by
  induction ms generalizing p with
  | nil =>
    simp only [play,Option.some.injEq] at h
    exact h ▸ r
  | cons m ms ih =>
    rw [play] at h
    unfold move? at h
    split at h
    · split at h
      · next ha => exact ih (royals_after r ha) h
      · contradiction
    · contradiction

theorem royals_play {ms : List Move} {q : Pos} (h : play start ms = some q) :
    q.board (q.royal q.turn) = some (q.turn,Kind.king) :=
  royals_of_play royals_start h q.turn
end Chess
