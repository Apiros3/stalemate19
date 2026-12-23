import DeathSweep

/-! Discharge the actual-mask hypothesis for the deaths.h sweep.
    This loop restarts its budget at the return cost for each mask.
    The available budget is the full spare field, before subtracting
    the survivor detour in column 22. -/
namespace Chess.Cpp.Victim
open Ledger Deaths Survivor Reconstruct Generator.Cpp
noncomputable section
open scoped Classical
attribute [local irreducible] levels

variable {cs : Option Bool} {q : Pos} {l : Labels} {ms : List Move}
    {n : Nat} {st : GState} {sub : List Sq} {row : Raw}
    {tg : Targets} {f : Surface} {d : Deaths.Table} {room : Nat}

def trial (cs : Option Bool) (q : Pos) (l : Labels) :=
  probe (cppPaths.paths cs (actual q l)) cs q l

def result (cs : Option Bool) (q : Pos) (l : Labels) (spare : Int) :=
  if spare < 0 ∨ ¬InitialGuards (cppPaths.empty cs) q l then empty
  else prices cs (actual q l) (trial cs q l) spare.toNat

def actualGrid (cs : Option Bool) (q : Pos) (l : Labels) :=
  grid cs (actual q l) (unpack (realMask cs q l))

theorem homes_for_row (v : Valid 5 q.board l) (ag : Agrees tg q l) :
    HomeRule (actualGrid cs q l) tg (actualExtra cs tg l) := by
  intro a ha s hs obstacle
  have rule := homes cs (actual q l) (unpack (realMask cs q l))
  obtain ⟨b,diff,⟨member,laneOff,stay,k,dest,plain⟩,same,screen⟩ := rule a ha s hs obstacle
  have stay' : actualExtra cs tg l b = false := by
    rw [mask_read v] at stay
    unfold actualExtra
    rw [ag b member]
    exact stay
  exact ⟨b,diff,⟨member,laneOff,stay',k,(ag b member).trans dest,plain⟩,same,screen⟩

theorem writes_for_row (ag : Agrees tg q l)
    (ok : Writes f (actual q l) d room) : Writes f tg d room := by
  constructor
  · intro a ha gone
    exact ok.direct a ha ((ag a ha).symm.trans gone)
  · intro a ha gone
    exact ok.promoted a ha ((ag a ha).symm.trans gone)

theorem affordable (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2 ≤ ms.length)
    (limit : ms.length ≤ n) (h : ThroughPlans q l cs st sub) (pr : Printed n st sub cs q l row) :
    let t := realMask cs q l
    let spare := getF row 17
    ∃ b : Nat, charged cs (actual q l) t ≤ b ∧ (b:Int) ≤ spare ∧
      trial cs q l t (b - charged cs (actual q l) t)=true ∧
      (b:Int) ≤ surplus q l cs ∧ lostRoom (n/2) q l ≤ spare.toNat - b := by
  have firstPos : startAt n=start ∨ startAt n=darkStart := by
    rcases size with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  have valid := h.actual.ok.valid
  have turn := h.actual.mate.whiteTurn
  have ag : Agrees (actual q l) q l := fun _ _ => rfl
  have allNamed : AllNamed (actual q l) q l := by
    intro x hx z here
    rw [ag.loc valid hx here]; simp
  have corrected := (h.corrected pl.trace firstPos len turn limit size).2.1
  rw [←pr.spare] at corrected
  have costHi := (normalized pl.trace firstPos len turn (by decide)).limit .labor
  simp only [initial,budget,saving] at costHi
  obtain ⟨eq,geom,rule⟩ := (valid_cppPaths (cs:=cs) valid).2
  generalize tab : cppPaths.paths cs (actual q l) (realMask cs q l) = t at eq geom rule
  subst cs
  obtain ⟨b,cost,pass,fee⟩ := accepted_returns (c:=startSide n) pl ag.ends allNamed
    turn (by omega) geom rule
  have ok := probe_hit valid tab cost pass
  have paid : charged t.mode (actual q l) (realMask t.mode q l) =
      2 * returnCount t.mode (actual q l) l := charged_actual _ _ _
  refine ⟨b,paid.symm ▸ cost,by omega,?_,?_,?_⟩
  · rw [paid,returnCount_eq]
    unfold trial
    rw [show b - 2 * ((origins.filter (actualExtra t.mode (actual q l) l)).length +
      (origins.filter (forcedHome t.mode (actual q l))).length) =
      b - 2 * forced t.mode (actual q l) -
       2 * (origins.filter (actualExtra t.mode (actual q l) l)).length by unfold forced; omega]
    exact ok
  · unfold surplus; omega
  · unfold lostRoom; omega

attribute [local irreducible] prices
theorem result_ok (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2 ≤ ms.length)
    (limit : ms.length ≤ n) (h : ThroughPlans q l cs st sub)
    (pr : Printed n st sub cs q l row) (wall : Sq → Bool) :
    let c := result cs q l (getF row 17)
    (c.base:Int) ≤ getF row 17 ∧ (c.base:Int) ≤ surplus q l cs ∧
    Writes (c.surface wall) (actual q l) (actualGrid cs q l) (lostRoom (n/2) q l) := by
  obtain ⟨b,pay,cap,hit,upper,room⟩ := affordable size pl len limit h pr
  have check := initial_guards size pl limit h (valid_cppPaths h.actual.ok.valid).1
  have branch := prices_correct (picked (mode:=cs) (tg:=actual q l) (out:=l))
    pay (Nat.le_trans (Nat.le_refl b) (show b ≤ (getF row 17).toNat by omega)) hit room wall
  have lo := branch.1
  unfold result
  rw [if_neg (by exact fun bad => bad.elim (by omega) (fun fail => fail check))]
  exact ⟨by omega,by omega,branch.2⟩

#print axioms result_ok
end
end Chess.Cpp.Victim
