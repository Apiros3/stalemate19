import Stalemate.Bounds.Ledger.Costs
namespace Chess.Ledger
open Kind Endpoint
noncomputable section

abbrev Weight := Sq → Int
def total (f : Weight) := (squares.map f).sum
def flag (a : Prop) [Decidable a] : Int := if a then 1 else 0
def count (p : Sq → Prop) [DecidablePred p] : Int := total (fun s => flag (p s))

theorem count_congr {p q : Sq → Prop} [DecidablePred p] [DecidablePred q] (h : p=q) :
    count p = count q := by
  cases h
  congr 1


theorem add_total (f g : Weight) :
    total f + total g = total (fun t => f t + g t) := by
  unfold total
  generalize squares = xs
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons] at *; omega

theorem sub_total (f g : Weight) :
    total f - total g = total (fun t => f t - g t) := by
  unfold total
  generalize squares = xs
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons] at *; omega

theorem mono_total {f g : Weight} (h : ∀ s ∈ squares, f s ≤ g s) : total f ≤ total g := by
  unfold total
  generalize squares = xs at *
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have head := h a (by simp)
    have tail := ih (fun t ht => h t (by simp [ht]))
    simp only [List.map_cons,List.sum_cons]; omega

theorem nonneg_total {f : Weight} (h : ∀ s ∈ squares, 0 ≤ f s) : 0 ≤ total f := by
  have t := mono_total (f:=fun _ => 0) h
  simpa [total] using t

theorem nonneg_count (p : Sq → Prop) [DecidablePred p] : 0 ≤ count p :=
  nonneg_total (by intro _ _; unfold flag; split <;> decide)

variable {q : Pos} (m : Placement q) (roof : Nat)
def unseen (t : Sq) := Friendly q t ∧ ¬m.occ t
def middle (t : Sq) := zone roof t = 1
def fronts (t : Sq) := m.Front t ∧ middle roof t
def joint (t : Sq) := m.Required t ∧ fronts m roof t
def blockers (t : Sq) := Enemy q t ∧ middle roof t

instance decUnseen (t : Sq) : Decidable (unseen m t) := by unfold unseen; infer_instance
instance decMiddle (t : Sq) : Decidable (middle roof t) := by unfold middle; infer_instance
instance decFronts (t : Sq) : Decidable (fronts m roof t) := by unfold fronts; infer_instance
instance decJoint (t : Sq) : Decidable (joint m roof t) := by unfold joint; infer_instance
instance decBlockers (t : Sq) : Decidable (blockers (q:=q) roof t) := by unfold blockers; infer_instance


theorem tally_live : count (Friendly q) = count m.occ + count (unseen m) := by
  unfold count; rw [add_total]
  congr 1; funext t
  by_cases o : m.occ t
  · simp [flag,unseen,o,m.partialOcc t o]
  · simp [flag,unseen,o]

theorem tally_required (h : Terminal q) : count m.Required ≤ count (unseen m) := by
  apply mono_total
  intro t _
  by_cases a : m.Required t
  · have ⟨no,yes⟩ := m.compulsory h a
    simp [flag,a,unseen,no,yes]
  · simp only [flag,a,if_false]; split <;> decide

/-- The subtraction of the intersection is necessary when forced squares
    and pawn fronts coincide. Every uncovered square is charged only once. -/
theorem tally_fronts (h : Terminal q) :
    count (fronts m roof) + count m.Required ≤
    count (joint m roof) + count (unseen m) + count (blockers (q:=q) roof) := by
  unfold count; rw [add_total,add_total,add_total]
  apply mono_total
  intro t _
  by_cases a : m.Required t
  · have ⟨no,yes⟩ := m.compulsory h a
    simp [flag,joint,a,unseen,no,yes]
    split <;> split <;> omega
  · by_cases b : fronts m roof t
    · have outside := b.1.1
      rcases (m.occupied h b.1).2 with own|foe
      · simp [flag,joint,a,b,unseen,own,outside]; split <;> omega
      · simp [flag,joint,a,b,blockers,foe,b.2]; split <;> omega
    · simp [flag,joint,a,b]; split <;> split <;> omega

variable (l : Labels) (cs : Option Bool) (d : Table)

def costAt (s : Sq) : Int :=
  if m.occ s then match q.board s with
    | some (_,z) => trip d cs s (l s).origin z
    | none => 0
  else 0

def offerAt (s : Sq) : Int :=
  if m.occ s then match q.board s with
    | some (_,z) => sacrifices s (l s).origin z
    | none => 0
  else 0

def Compatible : Prop :=
  ∀ t ∈ squares, ∀ z, q.board t = some (white,z) → resting cs t (l t).origin z → m.occ t

def Cheap : Prop :=
  ∀ t ∈ squares, m.occ t → q.board t = some (white,pawn) →
    (l t).origin.1 ≠ t.1 → min 5 t.2 ≤ roof

#check costAt
#check offerAt
#check Compatible
#check Cheap
end
end Chess.Ledger
