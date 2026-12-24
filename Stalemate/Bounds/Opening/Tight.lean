import Stalemate.Bounds.Opening.Loss
namespace Chess
open Kind

/-- After the two opening plies, consider a run in which every ply removes
    a ready file for c. Its king stays home. Enemy sliders either stay on
    their own back rank or finish on c's pawn rank or the rank in front. -/
structure Tight (p : Pos) (c : Side) : Prop where
  station : p.royal c = (4,back c)
  unique : ∀ a ∈ squares, ∀ k, p.board a = some (c,k) → k=king → a = (4,back c)
  sliders : ∀ a ∈ squares, ∀ d k, p.board a = some (d,k) → d ≠ c →
    (k=rook ∨ k=bishop ∨ k=queen) → a.2=back (!c) ∨ a.2=home c ∨ a.2=front c

private theorem declining {p : Pos} {k : Kind} {m : Move} {c : Side}
    (ok : allowed p k m = true)
    (drop : (liveFiles (after p k m).board c).length < (liveFiles p.board c).length) :
    (p.turn=c ∧ k=pawn) ∨ (p.turn ≠ c ∧ m.dst.2=home c) ∨ m.dst.2=front c := by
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
    exact no (.inl ⟨src.1.symm,src.2.symm⟩)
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

private theorem king_stays {p : Pos} {k : Kind} {m : Move} {c : Side}
    (t : Tight p c) (ok : allowed p k m = true)
    (drop : (liveFiles (after p k m).board c).length < (liveFiles p.board c).length) :
    ¬(p.turn=c ∧ k=king) := by
  have g := declining ok drop
  intro h
  obtain ⟨ht,hk⟩ := h
  subst k
  have rank : m.dst.2 = front c := by simpa [ht] using g
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at ok
  have sr := ok.1.1.1.1.2
  rw [ht] at sr
  have atHome := t.unique m.src ((mem_squares ..).mpr ok.1.1.1.1.1.1) king sr rfl
  have ps := ok.1.2
  simp only [pseudo,reduceCtorEq,↓reduceIte] at ps
  split at ps
  · simp only [castleOK,Bool.and_eq_true,decide_eq_true_eq] at ps
    have dest := ps.1.1.1.1.1.2
    rw [dest,ht] at rank
    cases c <;> simp [front,back] at rank
  · simp only [attacks,Bool.and_eq_true] at ps
    have nearRank := ps.2.2
    rw [atHome,rank] at nearRank
    cases c <;> contradiction

-- Only the mover, and a rook on a castle, can appear on a new square.
theorem new_piece {p : Pos} {k : Kind} {m : Move} {a : Sq} {d : Side} {z : Kind}
    (here : (after p k m).board a = some (d,z)) :
    p.board a = some (d,z) ∨
    (d=p.turn ∧ a=m.dst ∧ z=(if promotes p.turn k m.dst then m.promote else k)) ∨
    (d=p.turn ∧ a.2=back p.turn ∧ z=rook) := by
  let b := shift p.board m.src m.dst (p.turn, if promotes p.turn k m.dst then m.promote else k)
  have base : b a = some (d,z) ∨ (d=p.turn ∧ a.2=back p.turn ∧ z=rook) := by
    simp only [after] at here
    split at here
    · by_cases h : a=transit p.turn (short m)
      · simp [h,shift] at here
        exact .inr ⟨here.1.symm,by simp [h,transit],here.2.symm⟩
      · left
        change shift b _ _ _ a = _ at here
        unfold shift at here
        rw [if_neg h] at here
        split at here <;> simp_all
    · split at here
      · change (if a = (m.dst.1,m.src.2) then none else b a) = _ at here
        split at here
        · contradiction
        · exact .inl here
      · exact .inl here
  rcases base with h | h
  · unfold b shift at h
    split at h
    · rename_i ht
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      exact .inr (.inl ⟨h.1.symm,ht,h.2.symm⟩)
    · split at h
      · contradiction
      · exact .inl h
  · exact .inr (.inr h)

theorem tight_step {p q : Pos} {m : Move} {c : Side} (t : Tight p c)
    (step : move? p m = some q)
    (drop : (liveFiles q.board c).length < (liveFiles p.board c).length) : Tight q c := by
  unfold move? at step
  split at step
  · rename_i side k he
    split at step
    · rename_i ok
      cases step
      have stay := king_stays t ok drop
      have dec := declining ok drop
      constructor
      · change (if c=p.turn ∧ k=king then m.dst else p.royal c) = _
        exact (if_neg (fun u => stay ⟨u.1.symm,u.2⟩)).trans t.station
      · intro a mem z atA hz
        subst z
        rcases new_piece atA with orig|⟨clr,_,kind⟩|⟨_,_,bad⟩
        · exact t.unique a mem king orig rfl
        · simp only [allowed,Bool.and_eq_true] at ok
          have hp := ok.1.1.2
          split at kind
          · rename_i yes
            simp [yes,←kind] at hp
          · exact (stay ⟨clr.symm,kind.symm⟩).elim
        · contradiction
      · intro a mem d z atA ne slide
        rcases new_piece atA with orig|⟨clr,dst,_⟩|⟨clr,bk,_⟩
        · exact t.sliders a mem d z orig ne slide
        · subst d; subst a
          rcases dec with g | g | g
          · exact (ne g.1).elim
          · exact .inr (.inl g.2)
          · exact .inr (.inr g)
        · subst d
          left
          rw [bk]
          have diff : ∀ d c : Side, d ≠ c → d = !c := by decide
          rw [diff p.turn c ne]
    · contradiction
  · contradiction

theorem tight_history {p q : Pos} {ms : List Move} {c : Side} (t : Tight p c)
    (run : play p ms = some q)
    (cost : (liveFiles q.board c).length + ms.length ≤ (liveFiles p.board c).length) :
    Tight q c := by
  induction ms generalizing p with
  | nil => simp [play] at run; subst p; exact t
  | cons m ms ih =>
    rw [play] at run
    cases step : move? p m with
    | none => simp [step] at run
    | some r =>
      simp [step] at run
      have tail := losses run c
      have head := one_loss step c
      simp only [List.length_cons] at cost
      exact ih (tight_step t step (by omega)) run (by omega)
end Chess
