import Stalemate.Bounds.Opening.GuardStep
import Stalemate.Bounds.Opening.EightPlies
import Stalemate.Chess.Minimum

namespace Chess
open Kind

/-- The king is still home. Only one exceptional Black slider may have
    used a move that did not close a ready file. -/
structure Loose (p : Pos) : Prop where
  station : p.royal white = (4,0)
  unique : ∀ a ∈ squares, ∀ k, p.board a = some (white,k) → k=king → a = (4,0)
  sliders : ∃ u, ∀ a ∈ squares, ∀ z, p.board a = some (black,z) →
    z=rook ∨ z=bishop ∨ z=queen → a.2=7 ∨ a.2=1 ∨ a.2=2 ∨ a=u

theorem losing {p : Pos} {k : Kind} {m : Move} {c : Side}
    (ok : allowed p k m = true)
    (drop : (liveFiles (after p k m).board c).length < (liveFiles p.board c).length) :
    (p.turn=c ∧ k=pawn ∧ m.src.2=home c) ∨ (p.turn ≠ c ∧ m.dst.2=home c) ∨ m.dst.2=front c := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
  have src := ok.1.1.1.1.2
  have land := ok.1.1.1.2
  apply Decidable.byContradiction
  intro no
  apply Nat.not_le.mpr drop
  apply kept_count
  intro x _ h
  obtain ⟨pawnHere,empty⟩ := of_decide_eq_true h
  have startNe : (x,home c) ≠ m.src := by
    intro e
    rw [←e,pawnHere] at src
    simp only [Option.some.injEq,Prod.mk.injEq] at src
    exact no (.inl ⟨src.1.symm,src.2.symm,(congrArg Prod.snd e).symm⟩)
  have endNe : (x,home c) ≠ m.dst := by
    intro e
    by_cases ht : p.turn = c
    · simp [canLand,← e,pawnHere,ht] at land
    · exact no (.inr (.inl ⟨ht, (congrArg Prod.snd e).symm⟩))
  have endF : (x,front c) ≠ m.dst :=
    fun e => no (.inr (.inr (congrArg Prod.snd e).symm))
  have sH := ordinary_update p k m x (home c) (by cases c <;> decide)
  have sF := ordinary_update p k m x (front c) (by cases c <;> decide)
  apply decide_eq_true
  rw [sH,sF]
  simp [shift,startNe,endNe,endF,empty,pawnHere]

theorem drop_low {p : Pos} {k : Kind} {m : Move}
    (ok : allowed p k m = true)
    (drop : (liveFiles (after p k m).board white).length < (liveFiles p.board white).length) :
    Low p m := by
  rcases losing ok drop with ⟨turn,hk,hr⟩|⟨_,r⟩|r
  · subst k
    simp only [allowed,Bool.and_eq_true] at ok
    have ps := ok.1.2
    simp only [turn,hr,pseudo,pawnOK,nextRank,white,home,front,if_true] at ps
    constructor
    · split at ps <;> simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps <;> omega
    · simp [turn,white,black]
  · simp [Low,r,home,white]
  · simp [Low,r,front,white]

theorem king_rank {p : Pos} {k : Kind} {m : Move} (ok : allowed p k m = true)
    (unique : ∀ a ∈ squares, ∀ k, p.board a = some (white,k) → k=king → a = (4,0))
    (wk : p.turn=white ∧ k=king) : m.dst.2 ≤ 1 := by
  obtain ⟨turn,hk⟩ := wk
  subst k
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at ok
  have sr := ok.1.1.1.1.2
  rw [turn] at sr
  have atHome := unique m.src ((mem_squares ..).mpr ok.1.1.1.1.1.1) king sr rfl
  have ps := ok.1.2
  simp only [pseudo,reduceCtorEq,↓reduceIte] at ps
  split at ps
  · simp only [castleOK,Bool.and_eq_true,decide_eq_true_eq] at ps
    have dest := ps.1.1.1.1.1.2
    rw [dest,turn]; simp [back,white]
  · simp [attacks,near,one,atHome] at ps
    omega

theorem loose_step {p : Pos} {k : Kind} {m : Move} (ok : allowed p k m = true)
    (t : Loose p) (stationary : ¬(p.turn=white ∧ k=king))
    {u : Sq} (covered : ∀ a ∈ squares, ∀ z, p.board a = some (black,z) →
      z=rook ∨ z=bishop ∨ z=queen → a.2=7 ∨ a.2=1 ∨ a.2=2 ∨ a=u)
    (arrive : p.turn=black → m.dst.2=1 ∨ m.dst.2=2 ∨ m.dst=u) :
    Loose (after p k m) := by
  constructor
  · change (if white=p.turn ∧ k=king then m.dst else p.royal white) = _
    exact (if_neg (fun g => stationary ⟨g.1.symm,g.2⟩)).trans t.station
  · intro a ha z occ h
    subst z
    rcases new_piece occ with orig|⟨clr,_,kind⟩|⟨_,_,bad⟩
    · exact t.unique a ha king orig rfl
    · simp only [allowed,Bool.and_eq_true] at ok
      have hp := ok.1.1.2
      split at kind
      · rename_i yes
        simp [yes,←kind] at hp
      · exact (stationary ⟨clr.symm,kind.symm⟩).elim
    · contradiction
  · refine ⟨u,?_⟩
    intro a ha z occ slide
    rcases new_piece occ with orig|⟨clr,dst,_⟩|⟨clr,bk,_⟩
    · exact covered a ha z orig slide
    · subst a; exact .inr (arrive clr.symm)
    · left; rw [bk,←clr]; rfl

def Partial (p : Pos) : Prop := Loose p ∨ Guard p

private theorem partial_step {p q : Pos} {m : Move} (h : Partial p)
    (step : move? p m = some q)
    (drop : (liveFiles q.board white).length < (liveFiles p.board white).length) : Partial q := by
  obtain ⟨k,ok,rfl⟩ := step_iff.mp step
  have low := drop_low ok drop
  rcases h with t|g
  · have stationary : ¬ (p.turn=white ∧ k=king) := by
      intro wk
      have r := king_rank ok t.unique wk
      have h := losing ok drop
      simp [wk.1,wk.2,front,white] at h
      omega
    obtain ⟨u,h⟩ := t.sliders
    left; exact loose_step ok t stationary h (fun turn => (low.2 turn).imp_right Or.inl)
  · right; exact guard_step g ok low

private theorem partial_first {p q : Pos} {m : Move} (t : Tight p white) (g : Guard p)
    (step : move? p m = some q) : Partial q := by
  obtain ⟨k,ok,rfl⟩ := step_iff.mp step
  by_cases wk : p.turn=white ∧ k=king
  · have r := king_rank ok t.unique wk
    right
    exact guard_step g ok ⟨by omega,by simp [wk.1,white,black]⟩
  · have covers : ∀ a ∈ squares, ∀ z, p.board a = some (black,z) →
        z=rook ∨ z=bishop ∨ z=queen → a.2=7 ∨ a.2=1 ∨ a.2=2 ∨ a=m.dst :=
      fun a ha z occ slide => (g.sliders a ha z occ slide).imp_right (Or.imp_right Or.inl)
    have l : Loose p := ⟨t.station,t.unique,⟨m.dst,covers⟩⟩
    left
    exact loose_step ok l wk covers (fun _ => .inr (.inr rfl))

theorem partial_tail {p q : Pos} {ms : List Move} (h : Partial p)
    (run : play p ms = some q)
    (cost : (liveFiles q.board white).length + ms.length ≤ (liveFiles p.board white).length) :
    Partial q := by
  induction ms generalizing p with
  | nil => simp [play] at run; subst p; exact h
  | cons m ms ih =>
    rw [play] at run
    cases step : move? p m with
    | none => simp [step] at run
    | some r =>
      simp [step] at run
      have tail := losses run white
      have head := one_loss step white
      simp only [List.length_cons] at cost
      exact ih (partial_step h step (by omega)) run (by omega)

theorem partial_history {p q : Pos} {ms : List Move} (t : Tight p white) (g : Guard p)
    (run : play p ms = some q)
    (cost : (liveFiles q.board white).length + ms.length ≤ (liveFiles p.board white).length + 1) :
    Partial q := by
  induction ms generalizing p with
  | nil => simp [play] at run; subst p; exact .inr g
  | cons m ms ih =>
    rw [play] at run
    cases step : move? p m with
    | none => simp [step] at run
    | some r =>
      simp [step] at run
      have head := one_loss step white
      simp only [List.length_cons] at cost
      by_cases drop : (liveFiles r.board white).length < (liveFiles p.board white).length
      · have tt := tight_step t step drop
        obtain ⟨k,ok,rfl⟩ := step_iff.mp step
        exact ih tt (guard_step g ok (drop_low ok drop)) run (by omega)
      · exact partial_tail (partial_first t g step) run (by omega)

end Chess
