import Stalemate.Chess.Minimum

namespace Chess
open Kind

/-- A four-ply return to the exact initial move state. The model does
    not carry repetition counts or draw clocks. This construction is
    only used to exclude shorter games in this enlarged model. -/
def knightCycle := [mv 6 21, mv 62 45, mv 21 6, mv 45 62]
private def horse1 := after start knight (mv 6 21)
private def horse2 := after horse1 knight (mv 62 45)
private def horse3 := after horse2 knight (mv 21 6)
private def horse4 := after horse3 knight (mv 45 62)

private theorem loop_steps : play start knightCycle = some horse4 := by
  have h : allowed start knight (mv 6 21) = true ∧
      allowed horse1 knight (mv 62 45) = true ∧
      allowed horse2 knight (mv 21 6) = true ∧
      allowed horse3 knight (mv 45 62) = true := by decide +kernel
  have e1 : move? start (mv 6 21) = some horse1 := step_iff.mpr ⟨_,h.1,rfl⟩
  have e2 : move? horse1 (mv 62 45) = some horse2 := step_iff.mpr ⟨_,h.2.1,rfl⟩
  have e3 : move? horse2 (mv 21 6) = some horse3 := step_iff.mpr ⟨_,h.2.2.1,rfl⟩
  have e4 : move? horse3 (mv 45 62) = some horse4 := step_iff.mpr ⟨_,h.2.2.2,rfl⟩
  simp [knightCycle,play,e1,e2,e3,e4]

private theorem loop_board : horse4.board = start.board := by
  funext s
  change shift (shift (shift (shift start.board (6,0) (5,2) (white,knight))
    (6,7) (5,5) (black,knight)) (5,2) (6,0) (white,knight)) (5,5) (6,7) (black,knight) s = _
  by_cases a : s=(6,7)
  · subst s; rfl
  by_cases b : s=(5,5)
  · subst s; rfl
  by_cases c : s=(6,0)
  · subst s; rfl
  by_cases d : s=(5,2)
  · subst s; rfl
  simp only [shift,if_neg a,if_neg b,if_neg c,if_neg d]

private theorem loop_rights : horse4.rights = start.rights := by
  funext c sh
  cases c <;> cases sh <;> rfl

private theorem loop_pos : horse4 = start := by
  have pos_eq : ∀ p q : Pos, p.board=q.board → p.turn=q.turn → p.royal=q.royal →
      p.rights=q.rights → p.ep=q.ep → p=q := by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
    simp [Pos.mk.injEq]
    intros; simp_all
  exact pos_eq _ _ loop_board rfl (by funext c; cases c <;> rfl) loop_rights rfl

theorem exact_loop : play start knightCycle = some start := loop_steps.trans (congrArg some loop_pos)

theorem join_play {p q : Pos} {xs : List Move} (run : play p xs = some q)
    (ys : List Move) : play p (xs ++ ys) = play q ys := by
  induction xs generalizing p with
  | nil => simp [play] at run; subst q; simp
  | cons m ms ih =>
    rw [play] at run
    cases step : move? p m with
    | none => simp [step] at run
    | some r =>
      simp [step] at run
      simpa only [List.cons_append,play,step,Option.bind_some] using ih run

theorem add_four {n : Nat} (h : possibleAt n) : possibleAt (n+4) := by
  obtain ⟨ms,len,st⟩ := h
  refine ⟨knightCycle ++ ms,?_,?_⟩
  · rw [List.length_append,len]
    exact Nat.add_comm _ _
  · simpa only [endsStale,join_play exact_loop] using st

/-- Every possible length at most 18 has a representative in the
    four-ply window from 15 to 18. The two odd lengths and two even
    lengths must be retained separately. -/
theorem window {n : Nat} (h : possibleAt n) (le : n ≤ 18) :
    ∃ d ∈ [15,16,17,18], possibleAt d := by
  generalize e : 18-n = r
  induction r using Nat.strongRecOn generalizing n with
  | ind r ih =>
    by_cases low : n ≤ 14
    · exact ih (18-(n+4)) (by omega) (add_four h) (by omega) rfl
    · exact ⟨n,by simp; omega,h⟩

noncomputable def lastFour := [15,16,17,18].all fun n => !(seek n start)

theorem four_lengths : LeastStalemate 19 ↔ lastFour = true := by
  simp only [lastFour,List.all_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨_,first⟩ k hk
    cases value : seek k start
    · rfl
    · have b := first k ((start_iff k).mp value)
      simp at hk
      omega
  · intro no
    refine ⟨upper,?_⟩
    intro k success
    by_cases low : k ≤ 18
    · obtain ⟨n,range,win⟩ := window success low
      have f := no n range
      have t := (start_iff n).mpr win
      rw [f] at t
      exact Bool.noConfusion t
    · omega
#print axioms exact_loop
#print axioms four_lengths
end Chess
