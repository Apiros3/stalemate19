import Stalemate.Search.Survivors.SurvivorLoop
import Stalemate.Search.Captures.ReturnBudget

/-! The call of survives from plans, including the first-success budget.
    The table family supplies the distances for each choice of stationary
    officers. Only the table for the true choice needs geometric bounds. -/
namespace Chess.Cpp.Survivor
open Deaths Ledger Reconstruct Generator.Cpp
open scoped Deaths.FiniteTests
noncomputable section

variable {q : Pos} {l : Labels} {cs : Option Bool} {ms : List Move}
    {n : Nat} {st : GState} {sub : List Sq} {row : Raw}
    {d : Deaths.Table} {b : Nat}

def realMask (cs : Option Bool) (q : Pos) (l : Labels) :=
  mask (actualExtra cs (actual q l) l)

theorem mask_read (valid : Valid 5 q.board l) :
    unpack (realMask cs q l) = actualExtra cs (actual q l) l := by
  funext a
  by_cases m : a ∈ origins
  · exact decode m
  have none : actual q l a=none := by
    unfold actual
    cases f : findWhite q l a with
    | none => rfl
    | some pair =>
      obtain ⟨s,z⟩ := pair
      obtain ⟨_,occ,eq⟩ := findWhite_info f
      exact False.elim (m (eq ▸ in_origins valid occ))
  have bad : ¬(a.2=0 ∧ a.1<8) := by
    rintro ⟨h,k⟩
    exact m (List.mem_append_left _ (List.mem_map.mpr
      ⟨a.1,List.mem_range.mpr k,Prod.ext rfl h.symm⟩))
  simp [unpack,bad,actualExtra,none]

instance (d : Deaths.Table) (extra : Sq → Bool) (a s : Sq) :
    Decidable (Moving d extra a s) := by
  unfold Moving
  infer_instance

/-- The predecessor scan reads the moving bit via Active. Store the bit
    required by the trial mask for every held identity. -/
def mark (d : Deaths.Table) (extra : Sq → Bool) (q : Pos) (l : Labels)
    (r : Residual) : Labels := fun s =>
  let a := (l s).origin
  let k := refCost d.mode a
  if ∃ z, Held r q s z then
    { l s with paid := if Moving d extra a s then max (k+1) (l s).paid
                       else min k (l s).paid }
  else l s

theorem moving_bit {r : Residual} {extra : Sq → Bool} {s : Sq} {z : Kind}
    (hit : Held r q s z) :
    Active d (mark d extra q l r) s ↔ Moving d extra (l s).origin s := by
  have here := Exists.intro (p:=fun z => Held r q s z) z hit
  simp only [mark,if_pos here,Active]
  split <;> simp_all <;> omega

theorem mark_actual {r : Residual} {extra : Sq → Bool}
    (exactBit : ∀ s z, Held r q s z →
      (Active d l s ↔ Moving d extra (l s).origin s)) :
    mark d extra q l r = l := by
  funext s
  unfold mark
  dsimp
  split
  · next h =>
    obtain ⟨z,held⟩ := h
    have bit := exactBit s z held
    unfold Active at bit
    simp only [← bit]
    split
    · rw [Nat.max_eq_right (by omega)]
    · rw [Nat.min_eq_right (by omega)]
  · rfl

def forced (cs : Option Bool) (tg : Targets) :=
  (origins.filter (forcedHome cs tg)).length

/-- Restore the total budget when comparing the sum of individual costs.
    The charge for each forced or optional return occurs once in the sum. -/
def probe (tables : Nat → Deaths.Table) (cs : Option Bool) (q : Pos) (l : Labels)
    (bits left : Nat) :=
  let tg := actual q l
  let extra := unpack bits
  let t := tables bits
  let funds := Keys.spend (signature q l) cs + left + 2 * forced cs tg + 2 * pop bits
  let bill := survivorBill t extra tg
  if bill ≤ funds then
    let r := initialMask t tg extra q l (funds-bill)
    trySet t q (mark t extra q l r) (scanOrder tg) 65 r
  else false

def test (tables : Nat → Deaths.Table) (cs : Option Bool) (q : Pos) (l : Labels) :=
  run (mask (optional cs (actual q l))) (forced cs (actual q l)) (probe tables cs q l)

def used (tables : Nat → Deaths.Table) (cs : Option Bool) (q : Pos) (l : Labels)
    (w : Nat) := first (test tables cs q l) (w+1) 0

variable {tables : Nat → Deaths.Table}

theorem probe_hit (v : Valid 5 q.board l)
    (tab : tables (realMask d.mode q l)=d)
    (cost : 2 * returnCount d.mode (actual q l) l ≤ b)
    (pass : AcceptedReal d (actual q l) q l b) :
    probe tables d.mode q l (realMask d.mode q l)
      (b - 2 * forced d.mode (actual q l) -
       2 * (origins.filter (actualExtra d.mode (actual q l) l)).length) = true := by
  obtain ⟨left,_,_,bill,bits,yes⟩ := pass
  rw [returnCount_eq] at cost
  unfold probe
  dsimp only
  rw [tab,mask_read v]
  have popEq : pop (realMask d.mode q l) =
      (origins.filter (actualExtra d.mode (actual q l) l)).length :=
    pop_actual _ _ _
  rw [popEq]
  unfold forced
  rw [show Keys.spend (signature q l) d.mode +
          (b - 2 * (origins.filter (forcedHome d.mode (actual q l))).length -
           2 * (origins.filter (actualExtra d.mode (actual q l) l)).length) +
          2 * (origins.filter (forcedHome d.mode (actual q l))).length +
          2 * (origins.filter (actualExtra d.mode (actual q l) l)).length =
        Keys.spend (signature q l) d.mode + b by omega]
  rw [←bill,if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left,mark_actual bits]
  exact yes

theorem first_success (v : Valid 5 q.board l)
    (tab : tables (realMask d.mode q l)=d)
    (cost : 2 * returnCount d.mode (actual q l) l ≤ b)
    (pass : AcceptedReal d (actual q l) q l b) {w : Nat} (limit : b≤w) :
    used tables d.mode q l w ≤ b ∧
      test tables d.mode q l (used tables d.mode q l w)=true := by
  have ok := probe_hit v tab cost pass
  rw [returnCount_eq] at cost
  exact returned (forced:=forced d.mode (actual q l)) cost ok limit

/-- At the original nine-move budget w the search returns a passing used
    value, small enough even after applying the odd-game correction. -/
theorem chosen (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l)
    (len : 2 ≤ ms.length) (limit : ms.length ≤ n)
    (h : ThroughPlans q l cs st sub)
    (input : PeelInput (tables (realMask cs q l)) cs q l) :
    let u := used tables cs q l st.w
    test tables cs q l u=true ∧ u ≤ st.w ∧
      (u:Int) ≤ surplus q l cs ∧ PlanGuards q l st sub u ∧
      (u:Int) ≤ (st.w:Int)-(18-(n:Int)) := by
  have firstPos : startAt n=start ∨ startAt n=darkStart := by
    rcases size with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  have top : ms.length≤18 := by omega
  have ag : Agrees (actual q l) q l := fun _ _ => rfl
  have allNamed : AllNamed (actual q l) q l := by
    intro x hx z here
    rw [ag.loc h.actual.ok.valid hx here]; simp
  generalize tab : tables (realMask cs q l) = t at input
  obtain ⟨rfl,geom,rule⟩ := input
  obtain ⟨b,cost,pass,fee⟩ := accepted_returns (c:=startSide n) pl ag.ends allNamed
    h.actual.mate.whiteTurn (by omega) geom rule
  have s : (b:Int) ≤ surplus q l t.mode := by unfold surplus; omega
  have cap := h.shifted pl.trace firstPos len limit size s
  obtain ⟨ub,ok⟩ := first_success (w:=st.w) h.actual.ok.valid tab cost pass (by omega)
  have small : (used tables t.mode q l st.w:Int) ≤ surplus q l t.mode := by omega
  exact ⟨ok,by omega,small,h.numeric pl.trace firstPos top small,by omega⟩

#print axioms chosen
end
end Chess.Cpp.Survivor
