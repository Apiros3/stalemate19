import Stalemate.Bitboard.Loader.ProbeWalkFast
import Stalemate.Generation.Scan.ScanCombined

/-! Choose witnesses directly by their square, then memoize expensive
    membership tests. The truth of each decision is preserved. -/
namespace Chess.Generator.Scan.Rapid
open Chess.Kind Chess.Ledger Chess.Endpoint Chess.Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp
open scoped Run Geo
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

def backSq (t : Sq) : Sq := (t.1,t.2-1)

theorem inverse (p : Mask) (u : Sq) :
    (0<u.2 ∧ p (backSq u)) ↔ ∃ s, p s ∧ u=ahead s := by
  constructor
  · rintro ⟨pos,h⟩
    exact ⟨_,h,by simp [Prod.ext_iff,backSq,ahead];omega⟩
  · rintro ⟨s,h,rfl⟩
    simp [backSq,ahead,h]

def cheapBlock (x : Run) (sub : List Sq) : DecidablePred (block x.s sub) :=
  fun t => decidable_of_iff (0<t.2 ∧ top x.s (backSq t) ∧ backSq t ∉ sub) (by
    rw [inverse (fun s => top x.s s ∧ s ∉ sub) t]
    simp only [block,and_assoc])

def cheapMust (x : Run) (k : Sq) : DecidablePred (mustBlock x.s k) :=
  fun t => decidable_of_iff (0<t.2 ∧ top x.s (backSq t) ∧ ¬choice x.s k (backSq t)) (by
    rw [inverse (fun s => top x.s s ∧ ¬choice x.s k s) t]
    simp only [mustBlock,and_assoc])

def threatsAt (x : Run) (p : Mask) [DecidablePred p] (t : Sq) : Decidable (threats x.s p t) :=
  decidable_of_iff (pawnOn x.s t ∧ (p (t.1+1,t.2+1) ∨ (0<t.1 ∧ p (t.1-1,t.2+1)))) (by
    apply and_congr_right
    intro _
    constructor
    · rintro (on|⟨pos,on⟩)
      · exact ⟨_,on,rfl,by simp [Chess.one]⟩
      · exact ⟨_,on,rfl,by simp [Chess.one];omega⟩
    · rintro ⟨⟨a,b⟩,on,hb,eq⟩
      dsimp only at hb
      subst b
      simp [Chess.one] at eq
      rcases eq with rfl|left
      · exact .inl on
      · exact .inr ⟨by omega,by rw [show t.1-1=a by omega];exact on⟩)

def needAt (x : Run) (sub : List Sq) (db : DecidablePred (block x.s sub)) :
    DecidablePred (requested x.s sub) := fun t =>
  letI := db
  letI := @threatsAt x (block x.s sub) db t
  show Decidable (ask x.s t ∨ t∈sub ∨ threats x.s (block x.s sub) t) by infer_instance

#print axioms needAt
end Chess.Generator.Scan.Rapid
