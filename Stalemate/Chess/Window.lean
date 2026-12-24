import Stalemate.Bounds.Opening.TenPlies
import Stalemate.Chess.MirrorStart

namespace Chess

/-- The board-side convention of the separate endpoint calculation.
    All four test lengths end with the bottom player to move. -/
def whiteStuck (p : Pos) (n : Nat) : Prop :=
  ∃ (ms : List Move) (q : Pos), ms.length=n ∧
    play p ms = some q ∧ q.turn=white ∧ stale q=true

theorem window_normalized : LeastStalemate 19 ↔
    ¬whiteStuck darkStart 15 ∧ ¬whiteStuck start 16 ∧
    ¬whiteStuck darkStart 17 ∧ ¬whiteStuck start 18 := by
  have gen (n : Nat) : possibleAt n ↔ whiteStuck (if n%2=0 then start else darkStart) n := by
    rw [normalized_iff,normalized_parity]
    rfl
  have a : possibleAt 15 ↔ whiteStuck darkStart 15 := gen 15
  have b : possibleAt 16 ↔ whiteStuck start 16 := gen 16
  have c : possibleAt 17 ↔ whiteStuck darkStart 17 := gen 17
  have d : possibleAt 18 ↔ whiteStuck start 18 := gen 18
  rw [← a,← b,← c,← d]
  constructor
  · rintro ⟨_,first⟩
    exact ⟨fun h => (by have := first 15 h; omega),
           fun h => (by have := first 16 h; omega),
           fun h => (by have := first 17 h; omega),
           fun h => (by have := first 18 h; omega)⟩
  · rintro ⟨na,nb,nc,nd⟩
    refine ⟨upper,?_⟩
    intro n found
    by_cases lt : n≤18
    · obtain ⟨k,hk,win⟩ := window found lt
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl
      · exact (na win).elim
      · exact (nb win).elim
      · exact (nc win).elim
      · exact (nd win).elim
    · omega

#check window_normalized
#print axioms window_normalized
end Chess
