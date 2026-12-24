import Stalemate.Constructive.Lists
import Stalemate.Bounds.Travel.RouteDefs

/-! Counting White destinations in the specified route family. No chess
    legality assumption is needed for this pigeonhole argument. -/
namespace Chess.Route

theorem visits_size (c : Side) (ms : List Move) :
    (visits c ms).length = (ms.length + (if c=white then 1 else 0))/2 := by
  induction ms generalizing c with
  | nil => cases c <;> rfl
  | cons m ms ih =>
    cases c <;> simp [visits,white,ih] <;> omega

private theorem count_distinct {xs ys : List Sq} (nd : xs.Nodup)
    (incl : ∀ s ∈ xs, s ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    have mem := incl x (by simp)
    have rest : ∀ s ∈ xs, s ∈ ys.erase x := by
      intro s hs
      have off : s ≠ x := by intro eq; subst s; contradiction
      exact (List.finite_mem_erase_of_ne off).mpr (incl s (by simp [hs]))
    have n := ih tail rest
    rw [List.finite_length_erase_of_mem mem] at n
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons]; omega

theorem targets_distinct : targets.Nodup := by decide +kernel

theorem extra_destination {ms : List Move}
    (cover : ∀ t ∈ targets, t ∈ visits white ms)
    {s : Sq} (seen : s ∈ visits white ms) (extra : ¬allowedDst s) :
    19 ≤ ms.length := by
  have nd : (s::targets).Nodup := List.nodup_cons.mpr ⟨extra,targets_distinct⟩
  have size := count_distinct (ys:=visits white ms) nd (by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|member
    · exact seen
    · exact cover _ member)
  rw [visits_size,List.length_cons,show targets.length=9 from rfl,if_pos rfl] at size
  omega

theorem all_restricted {ms : List Move} (small : ms.length ≤ 18)
    (cover : ∀ t ∈ targets, t ∈ visits white ms) :
    ∀ s ∈ visits white ms, allowedDst s := by
  intro s seen
  by_cases has : s ∈ targets
  · exact has
  · have long := extra_destination cover seen has
    exact (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (by decide : 18 < 19) long) small).elim

private theorem same_size {xs ys : List Sq} (nd : xs.Nodup)
    (incl : ∀ s ∈ xs, s ∈ ys) (size : ys.length ≤ xs.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have eq : ys=[] := List.length_eq_zero_iff.mp (by simpa using size)
    exact eq ▸ .nil
  | cons x xs ih =>
    letI : BEq Sq := instBEqOfDecidableEq
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    have mem := incl x (by simp)
    have rest : ∀ s ∈ xs, s ∈ ys.erase x := by
      intro s hs
      have off : s ≠ x := by intro eq; subst s; contradiction
      exact (List.finite_mem_erase_of_ne off).mpr (incl s (by simp [hs]))
    have short : (ys.erase x).length ≤ xs.length := by
      rw [List.finite_length_erase_of_mem mem]
      rw [List.length_cons] at size
      omega
    exact (List.Perm.cons x (ih tail rest short)).trans (List.finite_perm_cons_erase mem).symm

theorem exact_route {ms : List Move} (small : ms.length ≤ 18)
    (cover : ∀ t ∈ targets, t ∈ visits white ms) :
    (ms.length=17 ∨ ms.length=18) ∧ targets.Perm (visits white ms) := by
  have lower := count_distinct targets_distinct cover
  have wh := visits_size white ms
  rw [if_pos rfl] at wh
  have nine : targets.length=9 := rfl
  exact ⟨by omega,same_size targets_distinct cover (by omega)⟩

theorem loyd_cover : ∀ t ∈ targets, t ∈ visits white loyd := by
  simp [targets,loyd,visits,white,mv]

theorem loyd_extra : xy 39 ∈ visits white loyd ∧ ¬allowedDst (xy 39) := by unfold allowedDst; decide +kernel

theorem loyd_lower : 19 ≤ loyd.length :=
  extra_destination loyd_cover loyd_extra.1 loyd_extra.2

#print axioms exact_route
#print axioms all_restricted
#print axioms loyd_lower
end Chess.Route
