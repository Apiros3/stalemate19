import Stalemate.Bounds.Opening.Pins

namespace Chess
open Kind

-- Castling and en passant never have secondary effects on these four ranks.
theorem ordinary_update (p : Pos) (k : Kind) (m : Move) (x r : Nat)
    (low : r = 1 ∨ r = 2 ∨ r = 5 ∨ r = 6) :
    (after p k m).board (x,r) =
      shift p.board m.src m.dst (p.turn, if promotes p.turn k m.dst then m.promote else k) (x,r) := by
  simp only [after]
  split
  · have ne : r ≠ back p.turn := by unfold back; split <;> omega
    simp [shift,corner,transit,ne]
  · split
    · rename_i ep
      have ht := (of_decide_eq_true ep).2.2.2.2
      have ne : r ≠ m.src.2 := by split at ht <;> omega
      simp [ne]
    · rfl

def damage (p : Pos) (k : Kind) (m : Move) (c : Side) : Nat :=
  if p.turn=c ∧ k=pawn ∧ m.src.2=home c then m.src.1 else m.dst.1

theorem preserve_ready {p : Pos} {k : Kind} {m : Move} (ok : allowed p k m = true)
    (c : Side) {x : Nat} (h : ready p.board c x = true)
    (other : x ≠ damage p k m c) : ready (after p k m).board c x = true := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
  have src := ok.1.1.1.1.2
  have land := ok.1.1.1.2
  have pseudoOk := ok.1.2
  obtain ⟨pawnHere,empty⟩ := of_decide_eq_true h
  have startNe : (x,home c) ≠ m.src := by
    intro e
    rw [← e,pawnHere] at src
    simp only [Option.some.injEq,Prod.mk.injEq] at src
    exact other (by simp [damage,← e,← src.1,← src.2])
  have ends : (x,home c) ≠ m.dst ∧ (x,front c) ≠ m.dst := by
    unfold damage at other
    split at other
    · rename_i hm
      obtain ⟨ht,hk,hr⟩ := hm
      subst k
      constructor
      · intro e
        simp [canLand,← e,pawnHere,ht] at land
      · intro e
        have diff : m.src.1 ≠ m.dst.1 := by rw [← e]; exact Ne.symm other
        have ep : takeEP p pawn m = false := by
          simp only [takeEP,ht,hr]
          cases c <;> simp [home]
        simp [pseudo,pawnOK,diff,ep,← e,empty,Ne.symm other] at pseudoOk
    · constructor <;> intro e <;> exact other (congrArg Prod.fst e)
  have sH := ordinary_update p k m x (home c) (by cases c <;> decide)
  have sF := ordinary_update p k m x (front c) (by cases c <;> decide)
  apply decide_eq_true
  rw [sH,sF]
  simp [shift,startNe,ends.1,ends.2,empty,pawnHere]

theorem kept_count {P Q : Nat → Bool} {l : List Nat}
    (h : ∀ x ∈ l, P x = true → Q x = true) :
    (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have tail := ih (fun x m => h x (by simp [m]))
    have head := h a (by simp)
    cases hP : P a <;> cases hQ : Q a <;> simp [hP,hQ] at head ⊢ <;> omega

theorem count_damage {P Q : Nat → Bool} {l : List Nat} (nd : l.Nodup)
    (f : Nat) (h : ∀ x, P x = true → x ≠ f → Q x = true) :
    (l.filter P).length ≤ (l.filter Q).length + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
    by_cases ha : a = f
    · subst a
      have tail : (l.filter P).length ≤ (l.filter Q).length := by
        apply kept_count
        exact fun x mem hp => h x hp (by intro e; subst x; contradiction)
      cases hP : P f <;> cases hQ : Q f <;> simp [hP,hQ] <;> omega
    · have tail := ih nd'
      have head : P a = true → Q a = true := fun hp => h a hp ha
      cases hP : P a <;> cases hQ : Q a <;> simp [hP,hQ] at head ⊢ <;> omega

theorem one_loss {p q : Pos} {m : Move} (h : move? p m = some q) (c : Side) :
    (liveFiles p.board c).length ≤ (liveFiles q.board c).length + 1 := by
  unfold move? at h
  split at h
  · rename_i side k he
    split at h
    · rename_i ok
      cases h
      exact count_damage (show files.Nodup by decide) (damage p k m c)
        (fun _ l ne => preserve_ready ok c l ne)
    · contradiction
  · contradiction

theorem losses {p q : Pos} {ms : List Move} (h : play p ms = some q) (c : Side) :
    (liveFiles p.board c).length ≤ (liveFiles q.board c).length + ms.length := by
  induction ms generalizing p with
  | nil => simp [play] at h; subst p; simp
  | cons m ms ih =>
    simp only [play] at h
    cases step : move? p m with
    | none => simp [step] at h
    | some r =>
      simp [step] at h
      have h₁ := one_loss step c
      have h₂ := ih h
      simp only [List.length_cons]
      omega
end Chess
