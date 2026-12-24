import Stalemate.Search.Victims.DeathGrid

/-! The update of the 64 death prices in deaths.h. Columns are pointwise.
    Writing zero unconditionally is the same as taking the minimum with
    zero. Skipped columns have value 99. -/
namespace Chess.Cpp.Victim
open Ledger Deaths Survivor
noncomputable section
attribute [local irreducible] levels

variable {cs : Option Bool} {tg : Targets} {extra : Sq → Bool} {a s : Sq}
    {d : Deaths.Table} {room : Nat}

def column (d : Deaths.Table) (room : Nat) (a s : Sq) : Nat :=
  if room=0 then
    if s=refSquare d.mode a then 0 else 99
  else if a.2=1 ∧ 6≤room then
    if d.obstacle a s then 99 else min 6 (d.reach a s)
  else if d.reach a s ≤ min 9 room then d.reach a s else 99

/-- Iterate missing men in origin order. -/
def write (d : Deaths.Table) (room : Nat) (tg : Targets)
    (s : Sq) : List Sq → Nat → Nat
  | [], c => c
  | i::is, c =>
    if missing tg i then write d room tg s is (min c (column d room i s))
    else write d room tg s is c

theorem write_le (ids : List Sq) (c : Nat) :
    write d room tg s ids c ≤ c := by
  induction ids generalizing c with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    rw [write]
    split
    · exact Nat.le_trans (ih _) (Nat.min_le_left _ _)
    · exact ih _

theorem writes_one {ids : List Sq} (ha : a ∈ ids) (gone : tg a=none) (c : Nat) :
    write d room tg s ids c ≤ column d room a s := by
  induction ids generalizing c with
  | nil => contradiction
  | cons i is ih =>
    rw [write]
    rcases List.mem_cons.mp ha with same|later
    · subst i
      rw [if_pos (by simp [missing,gone])]
      exact Nat.le_trans (write_le _ _) (Nat.min_le_right _ _)
    · split <;> exact ih later _

theorem column_direct (ha : a ∈ origins) (hs : s ∈ squares)
    (bound : (grid cs tg extra).reach a s ≤ room)
    (cheap : (grid cs tg extra).reach a s ≤ 9) :
    column (grid cs tg extra) room a s ≤ (grid cs tg extra).reach a s := by
  unfold column
  split
  · have zero := zero_reach ha (show (grid cs tg extra).reach a s = 0 by omega)
    rw [if_pos (show s = refSquare (grid cs tg extra).mode a from zero)]
    exact Nat.zero_le _
  · split
    · next big =>
      rw [if_neg (by rw [pawn_unblocked ha big.1 hs cheap]; simp)]
      exact Nat.min_le_right _ _
    · rw [if_pos (by omega)]; exact Nat.le_refl _

theorem column_promoted (row : a.2=1) (six : 6≤room) (free : d.obstacle a s=false) :
    column d room a s ≤ 6 := by
  unfold column
  rw [if_neg (by omega),if_pos ⟨row,six⟩,free,if_neg (by decide)]
  exact Nat.min_le_left _ _

structure Costs where
  base : Nat
  atSq : Sq → Nat

def Costs.surface (c : Costs) (wall : Sq → Bool) : Surface := ⟨wall,c.atSq⟩

def empty : Costs := ⟨99,fun _ => 99⟩

def update (c : Costs) (d : Deaths.Table) (tg : Targets) (needed room : Nat) : Costs where
  base := min c.base needed
  atSq := fun s => write d room tg s origins (c.atSq s)

structure Lower (x y : Costs) : Prop where
  base : x.base ≤ y.base
  atSq : ∀ s, x.atSq s ≤ y.atSq s

theorem Lower.refl (x : Costs) : Lower x x :=
  ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩

theorem Lower.trans {x y z : Costs} (xy : Lower x y) (yz : Lower y z) : Lower x z :=
  ⟨Nat.le_trans xy.base yz.base, fun s => Nat.le_trans (xy.atSq s) (yz.atSq s)⟩

theorem lower_update (c : Costs) (d : Deaths.Table) (tg : Targets) (needed room : Nat) :
    Lower (update c d tg needed room) c :=
  ⟨Nat.min_le_left _ _,fun _ => write_le _ _⟩

theorem Lower.sound {final c : Costs} {needed desired : Nat} (le : desired ≤ room)
    (below : Lower final (update c (grid cs tg extra) tg needed room))
    (wall : Sq → Bool) :
    final.base ≤ needed ∧ Writes (final.surface wall) tg (grid cs tg extra) desired := by
  refine ⟨Nat.le_trans below.base (Nat.min_le_right _ _),?_,?_⟩
  · intro a ha gone s hs bound cheap
    apply Nat.le_trans (below.atSq s)
    apply Nat.le_trans (writes_one ha gone _)
    exact column_direct ha hs (Nat.le_trans bound le) cheap
  · intro a ha gone row six s _ free
    apply Nat.le_trans (below.atSq s)
    apply Nat.le_trans (writes_one ha gone _)
    exact column_promoted row (Nat.le_trans six le) free

#print axioms Lower.sound
end
end Chess.Cpp.Victim
