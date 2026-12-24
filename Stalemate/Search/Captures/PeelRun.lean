import Stalemate.Search.Captures.PeelPass

/-! The greedy trySet loop, with abstract predicates for bitset tests.
    The input list may use any enumeration of the unpeeled destinations.
    A successful predecessor test removes one destination immediately.
    Clearing the castle by itself does not count as ordinary progress. -/
namespace Chess.Cpp.Deaths
open Kind Ledger Groups
noncomputable section

variable {d : Table} {p q : Pos} {out : Labels} {r : Residual}
    {tg : Targets} {extra : Sq → Bool} {left : Nat} {order : List Sq}

def size (r : Residual) := (squares.filter r.keep).length

def CanRemove (d : Table) (q : Pos) (out : Labels) (r : Residual) (s : Sq) :=
  ∃ z, Held r q s z ∧ Active d out s ∧ Predecessor d r q (out s).origin z s

open scoped FiniteTests

instance (d : Table) (q : Pos) (out : Labels) (r : Residual) (s : Sq) :
    Decidable (CanRemove d q out r s) := by
  unfold CanRemove
  infer_instance

def removeAt (r : Residual) (s : Sq) :=
  {r with keep:=fun t => r.keep t && decide (t≠s)}

def scan (d : Table) (q : Pos) (out : Labels) : List Sq → Residual → Residual
  | [],r => r
  | s::xs,r =>
    if CanRemove d q out r s then scan d q out xs (removeAt r s) else scan d q out xs r

def prepare (d : Table) (q : Pos) (out : Labels) (r : Residual) :=
  if PeelCastle d r q out then stripPair r d out else r

def trySet (d : Table) (q : Pos) (out : Labels) (order : List Sq) : Nat → Residual → Bool
  | 0,r => decide (¬Outstanding d r q out)
  | fuel+1,r =>
    let before := prepare d q out r
    let next := scan d q out order before
    if ¬Outstanding d next q out then true
    else if size next=size before then false
    else trySet d q out order fuel next

private theorem fewer {f g : Sq → Bool} (sub : ∀ x, f x=true → g x=true)
    (xs : List Sq) :
    (xs.filter f).length ≤ (xs.filter g).length ∧
    (∀ x ∈ xs, g x=true → f x=false → (xs.filter f).length < (xs.filter g).length) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have base := ih.1
    have first := sub a
    constructor
    · simp only [List.filter_cons]
      split <;> split <;> (try simp only [List.length_cons]) <;> first | omega | simp_all
    · intro x hx yes no
      rcases List.mem_cons.mp hx with eq|later
      · subst x
        simp only [List.filter_cons,no,yes,Bool.false_eq_true,if_false,if_true,List.length_cons]
        omega
      · have strict := ih.2 x later yes no
        simp only [List.filter_cons]
        split <;> split <;> (try simp only [List.length_cons]) <;> first | omega | simp_all

theorem prepared (kin : CaseMask d tg r q out) :
    CaseMask d tg (prepare d q out r) q out ∧
    (prepare d q out r).allowance=r.allowance ∧ size (prepare d q out r) ≤ size r := by
  unfold prepare
  split
  · have sub {s z} (h : Held (stripPair r d out) q s z) : Held r q s z :=
      ⟨h.1,((Bool.and_eq_true ..).mp h.2.1).1,h.2.2⟩
    refine ⟨⟨fun _ _ h => kin.unpromoted _ _ (sub h),fun _ _ h => kin.named _ _ (sub h),
      fun bad => by contradiction,?_⟩,rfl,?_⟩
    · intro s z h hit
      have same := h.2.1
      simp [stripPair,hit] at same
    · exact (fewer (f:=(stripPair r d out).keep) (g:=r.keep)
        (fun _ h => ((Bool.and_eq_true ..).mp h).1) squares).1
  · exact ⟨kin,rfl,Nat.le_refl _⟩

theorem scanned (kin : CaseMask d tg r q out) (xs : List Sq) :
    let next := scan d q out xs r
    CaseMask d tg next q out ∧ next.allowance=r.allowance ∧
      (size next < size r ∨ (next=r ∧ ∀ s ∈ xs, ¬CanRemove d q out r s)) := by
  induction xs generalizing r with
  | nil => exact ⟨kin,rfl,.inr ⟨rfl,by simp⟩⟩
  | cons a xs ih =>
    rw [scan]
    split
    · next can =>
      obtain ⟨z,held,_,_⟩ := can
      have sub {s y} (h : Held (removeAt r a) q s y) : Held r q s y :=
        ⟨h.1,((Bool.and_eq_true ..).mp h.2.1).1,h.2.2⟩
      have reduced : CaseMask d tg (removeAt r a) q out :=
        ⟨fun _ _ h => kin.unpromoted _ _ (sub h),fun _ _ h => kin.named _ _ (sub h),
          kin.castleOn,fun _ _ h => kin.pair _ _ (sub h)⟩
      have lt : size (removeAt r a)<size r :=
        (fewer (f:=(removeAt r a).keep) (g:=r.keep)
          (fun _ h => ((Bool.and_eq_true ..).mp h).1) squares).2 a held.1 held.2.1
          (by simp [removeAt])
      obtain ⟨yes,price,progress⟩ := ih reduced
      refine ⟨yes,price,.inl ?_⟩
      rcases progress with less|⟨same,_⟩
      · exact Nat.lt_trans less lt
      · rw [same];exact lt
    · next absent =>
      obtain ⟨yes,price,progress⟩ := ih kin
      refine ⟨yes,price,progress.imp_right ?_⟩
      rintro ⟨same,bad⟩
      refine ⟨same,?_⟩
      intro s h
      rcases List.mem_cons.mp h with rfl|later
      · exact absent
      · exact bad s later

theorem same_pass (proof : NeverStuck d tg extra q out left)
    (kin : CaseMask d tg r q out) (price : r.allowance=allowance d extra tg left)
    (none : ¬PeelOrdinary d (prepare d q out r) q out) :
    ¬Outstanding d (prepare d q out r) q out := by
  intro more
  unfold prepare at none more
  split at none
  · next grant =>
    rw [if_pos grant] at more
    rcases more with bad|⟨s,z,h,active⟩
    · contradiction
    · have prior : Held r q s z := ⟨h.1,((Bool.and_eq_true ..).mp h.2.1).1,h.2.2⟩
      exact none ((proof r kin price).2.2 grant ⟨s,z,prior,active⟩)
  · next wait =>
    rw [if_neg wait] at more
    exact none (((proof r kin price).2.1 more).resolve_left wait)

theorem trySet_success (proof : NeverStuck d tg extra q out left)
    (kin : CaseMask d tg r q out) (price : r.allowance=allowance d extra tg left)
    (complete : ∀ s z, Held r q s z → s ∈ order)
    {fuel : Nat} (enough : size r < fuel) : trySet d q out order fuel r=true := by
  induction fuel generalizing r with
  | zero => omega
  | succ fuel ih =>
    rw [trySet]
    let first := prepare d q out r
    let result := scan d q out order first
    obtain ⟨granted,cost,le⟩ := prepared kin
    obtain ⟨yes,fee,same⟩ := scanned granted order
    have startSub {s z} (h : Held first q s z) : Held r q s z := by
      unfold first prepare at h
      split at h
      · exact ⟨h.1,((Bool.and_eq_true ..).mp h.2.1).1,h.2.2⟩
      · exact h
    rcases same with less|⟨unchanged,fail⟩
    · have nextSub {s z} (h : Held result q s z) : Held first q s z := by
        have sub (xs : List Sq) (u : Residual) (h : Held (scan d q out xs u) q s z) :
            Held u q s z := by
          induction xs generalizing u with
          | nil => exact h
          | cons x xs k =>
            rw [scan] at h
            split at h
            · have f := k _ h
              exact ⟨f.1,((Bool.and_eq_true ..).mp f.2.1).1,f.2.2⟩
            · exact k _ h
        exact sub _ _ h
      have win := ih yes (fee.trans (cost.trans price))
        (fun _ _ h => complete _ _ (startSub (nextSub h))) (by omega)
      simp only [if_neg (Nat.ne_of_lt less),win,ite_self]
    · have blocked : ¬PeelOrdinary d first q out := by
        rintro ⟨s,z,h,active,valid⟩
        exact fail s (complete _ _ (startSub h)) ⟨z,h,active,valid⟩
      have done := same_pass proof kin price blocked
      simp only [unchanged,if_pos done]

#print axioms trySet_success
end
end Chess.Cpp.Deaths
