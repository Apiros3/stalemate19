import Stalemate.Bounds.Ledger.CastleLedger

/-! A long castle requires the original b1 knight to leave b1.
    If it ends on b1 it must also have returned. -/
namespace Chess.Ledger
open Kind

variable {roof : Nat} {p q : Pos} {m : Move} {l out : Labels} {k : Kind}
    {mode : Option Bool} {ms : List Move}

theorem long_empty (ok : allowed p k m = true) (side : p.turn=white)
    (castle : isCastle k m=true) (long : short m=false) : p.board (1,0) = none := by
  have src := (castle_info ok castle).2.1
  have ne : k ≠ pawn := by rw [(castle_info ok castle).1]; decide
  simp only [allowed,Bool.and_eq_true] at ok
  have ps := ok.1.2
  simp only [pseudo,if_neg ne,castle,if_true,castleOK,Bool.and_eq_true] at ps
  have clearPath := ps.1.1.2
  rw [src,side,long] at clearPath
  exact (clear_iff ..).mp clearPath (1,0) (by decide) (by decide)

def Detour (mode : Option Bool) (p : Pos) (l : Labels) : Prop :=
  mode = some false → ∀ z, p.board (1,0) = some (white,z) →
    (l (1,0)).origin=(1,0) → 2 ≤ (l (1,0)).paid

private theorem back_cost (shared : Shared mode p l)
    (ok : allowed p k m=true) (side : p.turn=white) (dst : (1,0)=m.dst)
    (orig : (l m.src).origin=(1,0)) : 1 ≤ (l m.src).paid := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
  have src := ok.1.1.1.1.2
  have ne : m.src ≠ (1,0) := by
    intro eq
    have land := ok.1.1.1.2
    simp [canLand,←dst,←eq,src] at land
  rw [side] at src
  obtain ⟨n,w,e⟩ := shared _ _ src (by rw [orig])
  rw [orig] at w
  have same : refSquare mode (1,0) = (1,0) := by
    cases mode with
    | none => rfl
    | some sh => cases sh <;> rfl
  rw [same] at w
  have pos : n≠0 := by
    intro zero; subst n
    have aux {t : Sq} (h : Walk k (1,0) t 0) : t=(1,0) := by cases h; rfl
    exact ne (aux w)
  omega

theorem detour_step (shared : Shared mode p l) (prev : Detour mode p l)
    (ok : allowed p k m=true) :
    Detour (advanceCastle mode p k m) (after p k m) (record roof p l k m) := by
  intro long z occ orig
  rcases occupied_record (roof:=roof) (l:=l) ok occ with
    ⟨old,_,_,tag⟩ | ⟨dst,unit,tag⟩ | ⟨_,transitEq,_,_⟩
  · rw [tag] at orig ⊢
    unfold advanceCastle at long
    split at long
    · next hit =>
        rw [long_empty ok hit.1 hit.2 (Option.some.inj long)] at old
        contradiction
    · exact prev long z old orig
  · rw [tag] at orig ⊢
    have side : p.turn=white := (congrArg Prod.fst unit).symm
    have earlier := back_cost shared ok side dst orig
    simp only [Label.add]; omega
  · cases hs : short m <;> simp [transit,hs] at transitEq

theorem Trace.shared_detour (run : Trace roof p l ms q out)
    (good : Valid roof p.board l) (clean : Pristine p l) (share : Shared mode p l)
    (detour : Detour mode p l) :
    ∃ final, Shared final q out ∧ Detour final q out := by
  induction run generalizing mode with
  | nil => exact ⟨mode,share,detour⟩
  | cons ok _ ih =>
    exact ih (valid_step good ok) (pristine_step clean ok)
      (shared_step good clean share ok) (detour_step share detour ok)

theorem Trace.from_start_detour (run : Trace roof p birth ms q out)
    (first : p=start ∨ p=darkStart) :
    ∃ mode, Shared mode q out ∧ Detour mode q out := by
  have clean : Pristine p birth := by rcases first with rfl|rfl <;> exact pristine_start
  have share : Shared none p birth := by rcases first with rfl|rfl <;> exact shared_start
  have good : Valid roof p.board birth := by rcases first with rfl|rfl <;> exact initial_valid _
  exact run.shared_detour good clean share (by intro h; contradiction)

#print axioms Trace.from_start_detour
end Chess.Ledger
