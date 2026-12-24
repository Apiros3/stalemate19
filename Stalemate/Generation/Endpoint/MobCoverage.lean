import Stalemate.Generation.Endpoint.KingCoverage

/-! Partial board relaxation underlying king-escape coverage and pin
    requirements. Retain just the friendly occupancy and any compulsory
    enemy blockers. The colors and types of these obstacles are irrelevant
    when tracing an attack by a specified man. -/
namespace Chess.Endpoint
open Kind

/-- The attacks that cannot be screened by any intervening man. -/
def Unscreenable (z : Kind) (a k : Sq) : Prop :=
  attacks (fun _ => none) black z a k=true ∧ (z=pawn ∨ z=knight ∨ Near a k)

theorem Unscreenable.reach {z : Kind} {a k : Sq} (no : Unscreenable z a k) (b : Board) :
    attacks b black z a k=true := by
  obtain ⟨hit,h⟩ := no
  rcases h with rfl|rfl|adj
  · exact hit
  · exact hit
  apply Decidable.byContradiction
  intro miss
  apply (moved_off_line hit miss).2
  apply (clear_iff ..).mpr
  intro u _ line
  simp only [between,mid,decide_eq_true_eq] at line
  unfold Near at adj
  rcases line with e|e|e|e <;> omega

theorem Terminal.no_check {p : Pos} (h : Terminal p) {a : Sq} {z : Kind} (ha : a ∈ squares)
    (occ : p.board a=some (black,z)) : ¬Unscreenable z a (p.royal white) := by
  intro no
  have check : attacked p.board white (p.royal white) = true :=
    (attack_iff ..).mpr ⟨a,ha,black,z,occ,by decide,no.reach _⟩
  have mate := h.mate
  simp [stale,inCheck,h.whiteTurn,check] at mate

/-- Place a dummy man wherever the occupancy mask is set. -/
def maskBoard (occ : Sq → Bool) : Board :=
  fun x => if occ x then some (white,pawn) else none

/-- The mask lifts the white king and retains a subset of obstacles. -/
def ObstacleMask (p : Pos) (occ : Sq → Bool) : Prop :=
  ∀ x ∈ squares, occ x = true → x ≠ p.royal white ∧ p.board x ≠ none

theorem ObstacleMask.thinner {p : Pos} {occ : Sq → Bool} (sub : ObstacleMask p occ) :
    Thinner (maskBoard occ) (vacated p) := by
  intro u hu empty
  by_cases present : occ u = true
  · obtain ⟨ne,atU⟩ := sub _ hu present
    exact (atU (by simpa [vacated,ne] using empty)).elim
  · simp [maskBoard,present]

theorem Terminal.mob_source {p : Pos} (h : Terminal p) {t : Sq}
    (ht : t ∈ squares) (ne : t ≠ p.royal white) (adj : Near (p.royal white) t)
    (notOwn : ¬Friendly p t) :
    ∃ a ∈ squares, ∃ z, a ≠ t ∧ a ≠ p.royal white ∧ p.board a = some (black,z) ∧
      ¬Unscreenable z a (p.royal white) ∧ ∀ occ, ObstacleMask p occ →
        attacks (maskBoard occ) black z a t = true := by
  obtain ⟨a,ha,z,diff,nk,atA,hit,_⟩ := h.king_defender ht ne adj notOwn
  exact ⟨a,ha,z,diff,nk,atA,h.no_check ha atA,
    fun _ sub => attacks_thinner hit sub.thinner⟩

/-- Every actual pinning man survives the relaxation. The gap from the
    king to the pinned man is empty, and the source behind that man is
    visible through all retained obstacles. -/
theorem Terminal.mob_pin {p : Pos} (h : Terminal p) {s a : Sq} (pin : AbsolutePin p s a) :
    ∃ z, p.board a = some (black,z) ∧ (z=rook ∨ z=bishop ∨ z=queen) ∧
      ¬Unscreenable z a (p.royal white) ∧ between a (p.royal white) s = true ∧
      ∀ occ, ObstacleMask p occ →
        (∀ u ∈ squares, between a (p.royal white) u=true → u ≠ s → occ u=false) ∧
        attacks (fun u => if u=s then none else maskBoard occ u) black z a (p.royal white) = true := by
  obtain ⟨ha,⟨d,z,atA,enemy,slide,att⟩,bet,openRay⟩ := pin
  rw [h.whiteTurn] at enemy att bet openRay
  have dark : d=black := by cases d <;> first | rfl | exact (enemy rfl).elim
  subst d
  refine ⟨z,atA,slide,h.no_check ha atA,bet,?_⟩
  intro occ sub
  constructor
  · intro u hu midLine ne
    exact Bool.eq_false_iff.mpr fun present =>
      (sub _ hu present).2 (openRay _ hu midLine ne)
  · apply attacks_thinner att
    intro u hu empty
    by_cases same : u=s
    · simp [same]
    · have free : p.board u = none := by simpa [same] using empty
      have off : occ u=false := Bool.eq_false_iff.mpr fun active => (sub _ hu active).2 free
      simp [maskBoard,off]

#print axioms Terminal.mob_source
#print axioms Terminal.mob_pin
end Chess.Endpoint
