import Stalemate.Search.Victims.DeathColumns

/-! C++ deaths.h. Iterate masks in increasing submask order. For each
    affordable mask, test increasing budgets and write every missing
    identity at the first success. Later masks only decrease the entries. -/
namespace Chess.Cpp.Victim
open Ledger Deaths Survivor
noncomputable section
attribute [local irreducible] levels

variable {cs : Option Bool} {tg : Targets} {q : Pos} {l : Labels}
    {spare b room e home fuel t : Nat} {trial : Nat → Nat → Bool}

def charged (cs : Option Bool) (tg : Targets) (e : Nat) : Nat :=
  2 * (origins.filter fun a => unpack e a || forcedHome cs tg a).length

theorem charged_actual (cs : Option Bool) (tg : Targets) (l : Labels) :
    charged cs tg (mask (actualExtra cs tg l)) = 2 * returnCount cs tg l := by
  unfold charged returnCount returnMask
  congr 2
  apply List.filter_congr
  intro i hi
  rw [decode hi]

theorem charge_nonzero {e : Nat} (positive : 0<e) (small : e<256) :
    2 ≤ charged cs tg e := by
  have many := pop_pos positive small
  unfold pop at many
  obtain ⟨i,mem⟩ := List.length_pos_iff_exists_mem.mp many
  obtain ⟨hi,bit⟩ := List.mem_filter.mp mem
  have h : i ∈ origins.filter (fun a => unpack e a || forcedHome cs tg a) :=
    List.mem_filter.mpr ⟨hi,by simp [bit]⟩
  have len := List.length_pos_of_mem h
  unfold charged
  omega

def needed (cs : Option Bool) (tg : Targets) (trial : Nat → Nat → Bool)
    (spare e : Nat) :=
  let k := charged cs tg e
  first (fun u => trial e (u-k)) (spare+1-k) k

def one (cs : Option Bool) (tg : Targets) (trial : Nat → Nat → Bool)
    (spare e : Nat) (c : Costs) :=
  if charged cs tg e ≤ spare then
    let cost := needed cs tg trial spare e
    if cost ≤ spare then update c (grid cs tg (unpack e)) tg cost (spare-cost)
    else c
  else c

def sweep (cs : Option Bool) (tg : Targets) (trial : Nat → Nat → Bool)
    (spare home : Nat) : Nat → Nat → Costs → Costs
  | 0, _, c => c
  | fuel+1, e, c =>
    let out := one cs tg trial spare e c
    if spare < 2 then out
    else
      let next := (e + 256 - home) &&& home
      if next=0 then out else sweep cs tg trial spare home fuel next out

def prices (cs : Option Bool) (tg : Targets) (trial : Nat → Nat → Bool) (spare : Nat) :=
  sweep cs tg trial spare (mask (optional cs tg)) 256 0 empty

theorem one_le (c : Costs) : Lower (one cs tg trial spare e c) c := by
  unfold one
  split
  · dsimp only
    split
    · exact lower_update _ _ _ _ _
    · exact .refl _
  · exact .refl _

theorem sweep_le (c : Costs) : Lower (sweep cs tg trial spare home fuel e c) c := by
  induction fuel generalizing e c with
  | zero => exact .refl _
  | succ n ih =>
    rw [sweep]
    split
    · exact one_le _
    · dsimp only; split
      · exact one_le _
      · exact (ih _).trans (one_le _)

/-- Find the point at which a particular mask is processed. -/
theorem sweep_visits (c : Costs) (byteHome : home < 256)
    (sub : t &&& home=t) (afford : charged cs tg t ≤ spare)
    (start : e &&& home=e) (le : e≤t) (steps : t-e<fuel) :
    ∃ prior, Lower (sweep cs tg trial spare home fuel e c)
      (one cs tg trial spare t prior) := by
  induction fuel generalizing e c with
  | zero => exact (Nat.not_lt_zero _ steps).elim
  | succ n ih =>
    rw [sweep]
    by_cases eq : e=t
    · subst e
      refine ⟨c,?_⟩
      split
      · exact .refl _
      · dsimp only; split
        · exact .refl _
        · exact sweep_le _
    have small : t<256 := by
      have ub : t &&& home ≤ home := Nat.and_le_right
      omega
    have pos := charge_nonzero (cs:=cs) (tg:=tg) (by omega : 0<t) small
    obtain ⟨lt,ub⟩ := step byteHome start sub (by omega)
    have nonzero : (e + 256 - home) &&& home ≠ 0 := by omega
    simp only [if_neg (show ¬spare < 2 by omega), if_neg nonzero]
    exact ih _ (by rw [Nat.and_assoc,Nat.and_self]) ub (by omega)

theorem success (pay : charged cs tg t ≤ b) (cap : b ≤ spare)
    (hit : trial t (b-charged cs tg t)=true) :
    needed cs tg trial spare t ≤ b := by
  exact (first_le (test:=fun u => trial t (u-charged cs tg t)) (b:=b)
    hit pay (show b < charged cs tg t + (spare+1-charged cs tg t) by omega)).1

theorem prices_correct (sub : t &&& mask (optional cs tg)=t)
    (pay : charged cs tg t ≤ b) (cap : b ≤ spare)
    (hit : trial t (b-charged cs tg t)=true)
    (enough : room ≤ spare-b) (wall : Sq → Bool) :
    let c := prices cs tg trial spare
    c.base ≤ b ∧ Writes (c.surface wall) tg (grid cs tg (unpack t)) room := by
  have byteHome := byte (optional cs tg)
  have small : t < 256 := by
    have ub : t &&& mask (optional cs tg) ≤ mask (optional cs tg) := Nat.and_le_right
    omega
  obtain ⟨prior,below⟩ := sweep_visits (trial:=trial) (e:=0) (fuel:=256) empty
    byteHome sub (Nat.le_trans pay cap) (by simp) (Nat.zero_le _) (by omega)
  have lo := success pay cap hit
  unfold one at below
  simp only [if_pos (Nat.le_trans pay cap),if_pos (Nat.le_trans lo cap)] at below
  have good := Lower.sound (desired:=room) (by omega) below wall
  exact ⟨Nat.le_trans good.1 lo,good.2⟩

#print axioms prices_correct
end
end Chess.Cpp.Victim
