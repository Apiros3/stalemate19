import Stalemate.Bounds.Opening.Barrier
namespace Chess
open Kind

def rankEntry (p : Pos) (k : Kind) (m : Move) : Prop :=
  p.turn=white ∧ k=king ∧ m.dst.2=1

abbrev filesLeft (p : Pos) := (liveFiles p.board white).length

/-- A free step here either closes a ready file or brings the king
    to the rank of its home pawns. -/
def Basic (p : Pos) (k : Kind) (m : Move) : Prop :=
  filesLeft (after p k m) < filesLeft p ∨ rankEntry p k m

local instance (p : Pos) (k : Kind) (m : Move) : Decidable (rankEntry p k m) := by
  unfold rankEntry
  infer_instance

local instance (p : Pos) (k : Kind) (m : Move) : Decidable (Basic p k m) := by
  unfold Basic
  infer_instance

private theorem basic_low {p : Pos} {k : Kind} {m : Move} (ok : allowed p k m = true)
    (basic : Basic p k m) : Low p m := by
  rcases basic with drop | ⟨turn,_,dst⟩
  · exact drop_low ok drop
  · simp [Low,turn,dst,white,black]

private theorem black_needs_pawn {p : Pos} {k : Kind} {m : Move}
    (ok : allowed p k m = true) (drop : filesLeft (after p k m) < filesLeft p)
    (bt : p.turn=black) : p.board (m.dst.1,1) = some (white,pawn) := by
  apply Decidable.byContradiction
  intro miss
  apply Nat.not_le.mpr drop
  apply kept_count
  intro x _ h
  have pawnHere := (of_decide_eq_true h).1
  apply preserve_ready ok white h
  simp [damage,bt,black,white]
  intro e; subst x
  exact miss pawnHere

private theorem basic_restricted {p : Pos} {k : Kind} {m : Move}
    (b : Barrier p) (ok : allowed p k m = true) (basic : Basic p k m) : Restricted p k m := by
  have low := basic_low ok basic
  constructor
  · intro bt; have := low.2 bt; omega
  · intro _; exact .inl low.1
  · intro wt dst pawnMove
    rcases basic with drop | ⟨_,bad,_⟩
    · have src := losing ok drop
      simp [wt,pawnMove,dst,white,front,home] at src
      simp only [allowed,Bool.and_eq_true] at ok
      have ps := ok.1.2
      simp [pawnMove,pseudo,pawnOK,wt,src,home,front,nextRank,white,dst] at ps
    · simp [pawnMove] at bad
  · intro bt edge
    rcases basic with drop | ⟨wt,_⟩
    · exact b.screens _ edge (black_needs_pawn ok drop bt)
    · simp [bt,white,black] at wt

private theorem basic_clean {p : Pos} {k : Kind} {m : Move}
    (c : Clean p) (ok : allowed p k m = true) (basic : Basic p k m) : Clean (after p k m) := by
  rcases basic with drop | ⟨wt,hk,dst⟩
  · exact clean_step c ok drop
  · subst k; exact clean_king c ok wt dst

/-- The first move to destroy the home-rank condition either arrives on
    the home rank, or takes one of our rooks off that rank. -/
private theorem first_break {p : Pos} {k : Kind} {m : Move}
    (g : Guard p) (c : Clean p) (ok : allowed p k m = true)
    : Clean (after p k m) ∨ Restricted p k m := by
  by_cases action : m.dst.2=0 ∨ (p.turn=white ∧ k=rook ∧ m.src.2=0)
  case neg =>
    have dst : m.dst.2 ≠ 0 := fun d => action (.inl d)
    left
    refine clean_move c ok dst (fun w r h => action (.inr ⟨w,r,h⟩)) ?_
    intro turn castle
    have hk := of_decide_eq_true ((Bool.and_eq_true ..).mp castle).1
    have np : k ≠ pawn := by simp [hk]
    simp only [allowed,Bool.and_eq_true] at ok
    have ps := ok.1.2
    simp only [pseudo,if_neg np,castle,if_true,castleOK,Bool.and_eq_true,decide_eq_true_eq] at ps
    have dest := ps.1.1.1.1.1.2
    exact dst (by rw [dest,turn]; rfl)
  right
  constructor
  · intro bt; rcases action with h | ⟨wt,_⟩
    · omega
    · simp [bt,black,white] at wt
  · intro wt; rcases action with h | ⟨_,u⟩
    · left; omega
    · exact .inr u
  · intro _ dst; rcases action with h | ⟨_,hk,_⟩
    · omega
    · simp [hk]
  · intro _ edge; exact g.screens _ edge

/-- If the final king is on rank 2 and is not yet there, a non-damaging
    step is still required. This credit is independent of the move budget. -/
def entryDue (p : Pos) : Nat := if (p.royal white).2=1 then 0 else 1

private theorem entry_order {p : Pos} {k : Kind} {m : Move} (notEntry : ¬rankEntry p k m) :
    entryDue p ≤ entryDue (after p k m) := by
  unfold entryDue
  simp only [after]
  by_cases moving : white=p.turn ∧ k=king
  · have no : m.dst.2≠1 := fun h => notEntry ⟨moving.1.symm,moving.2,h⟩
    simp only [if_pos moving,if_neg no]
    split <;> omega
  · simp only [if_neg moving]; exact Nat.le_refl _

private theorem credit_basic {p : Pos} {k : Kind} {m : Move}
    (ok : allowed p k m = true) :
    filesLeft p + entryDue p ≤ filesLeft (after p k m) + entryDue (after p k m) + 1 := by
  by_cases enter : rankEntry p k m
  · have noDrop : filesLeft p ≤ filesLeft (after p k m) := by
      apply Nat.le_of_not_lt
      intro drop
      obtain ⟨wt,hk,dst⟩ := enter
      have h := losing ok drop
      simp [wt,hk,dst,front,white] at h
    have due : entryDue p ≤ 1 := by unfold entryDue; split <;> omega
    omega
  · have move : move? p m = some (after p k m) := step_iff.mpr ⟨k,ok,rfl⟩
    have one : filesLeft p ≤ filesLeft (after p k m) + 1 := one_loss move white
    have ord := entry_order enter
    omega

private theorem credit_spare {p : Pos} {k : Kind} {m : Move}
    (notBasic : ¬Basic p k m) :
    filesLeft p + entryDue p ≤ filesLeft (after p k m) + entryDue (after p k m) := by
  have noDrop : filesLeft p ≤ filesLeft (after p k m) :=
    Nat.le_of_not_lt (fun h => notBasic (.inl h))
  have ord := entry_order (p:=p) (m:=m) (k:=k) (fun h => notBasic (.inr h))
  omega

private theorem credit_history {p q : Pos} {ms : List Move} (run : play p ms = some q) :
    filesLeft p + entryDue p ≤ filesLeft q + entryDue q + ms.length := by
  induction ms generalizing p with
  | nil => simp [play] at run; subst p; simp
  | cons m ms ih =>
    rw [play] at run
    cases step : move? p m with
    | none => simp [step] at run
    | some r =>
      simp [step] at run
      obtain ⟨k,ok,rfl⟩ := step_iff.mp step
      have head := credit_basic ok
      have tail := ih run
      simp only [List.length_cons]
      omega

theorem basic_tail {p q : Pos} {ms : List Move} (run : play p ms = some q)
    (cost : filesLeft q + entryDue q + ms.length ≤ filesLeft p + entryDue p) :
    (Clean p → Clean q) ∧ (Barrier p → Barrier q) := by
  induction ms generalizing p with
  | nil => simp [play] at run; subst p; exact ⟨id,id⟩
  | cons m ms ih =>
    rw [play] at run
    cases step : move? p m with
    | none => simp [step] at run
    | some r =>
      simp [step] at run
      obtain ⟨k,ok,rfl⟩ := step_iff.mp step
      have head := credit_basic ok
      have tail := credit_history run
      simp only [List.length_cons] at cost
      have basic : Basic p k m := by
        apply Decidable.byContradiction; intro no
        have := credit_spare no; omega
      have next := ih run (by omega)
      exact ⟨fun c => next.1 (basic_clean c ok basic),
        fun b => next.2 (barrier_step b ok (basic_restricted b ok basic))⟩

theorem one_spare {p q : Pos} {ms : List Move} (g : Guard p) (c : Clean p)
    (high : HighPawns p) (run : play p ms = some q)
    (cost : filesLeft q + entryDue q + ms.length ≤ filesLeft p + entryDue p + 1) :
    Clean q ∨ Barrier q := by
  induction ms generalizing p with
  | nil => simp [play] at run; subst p; exact .inl c
  | cons m ms ih =>
    rw [play] at run
    cases step : move? p m with
    | none => simp [step] at run
    | some r =>
      simp [step] at run
      obtain ⟨k,ok,rfl⟩ := step_iff.mp step
      have head := credit_basic ok
      simp only [List.length_cons] at cost
      by_cases basic : Basic p k m
      · have low := basic_low ok basic
        have restr := basic_restricted (to_barrier g high) ok basic
        exact ih (guard_step g ok low) (basic_clean c ok basic)
          (high_next ok high restr.blackLow) run (by omega)
      · have non := credit_spare basic
        have tail := basic_tail run (by omega)
        rcases first_break g c ok with stable | restricted
        · exact .inl (tail.1 stable)
        · exact .inr (tail.2 (barrier_step (to_barrier g high) ok restricted))

end Chess
