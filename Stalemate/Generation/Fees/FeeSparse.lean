import Stalemate.Generation.Fees.FeeRoute

/-! Sparse label and target caches, and a reverse pass that records whether
    the mask changed. The cache fallback is exact even for malformed rows. -/
namespace Chess.Generator.Scan.Rapid.Origin
open Chess.Kind Chess.Ledger Chess.Endpoint Chess.Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp
open Chess.Cpp.Victim Chess.Cpp.Victim.Exec Chess.Cpp.Deaths
set_option maxHeartbeats 350000
set_option maxRecDepth 12000

private def fill {α : Type} (f : Sq → α) : List Sq → Array (Option α)
  | [] => Array.replicate 64 none
  | a::l =>
    let v := fill f l
    if inside a then v.setIfInBounds (index a) (some (f a)) else v

theorem fill_ok {α : Type} (f : Sq → α) (l : List Sq) {s : Sq} (hs : s∈squares) :
    ((fill f l)[index s]?.join.getD (f s)) = f s := by
  induction l with
  | nil => simp [fill,Array.getElem?_replicate,Fast.square_lt hs]
  | cons a l ih =>
    simp only [fill]
    split
    · next yes =>
      have on : a∈squares := by simpa [inside,mem_squares] using yes
      by_cases eq : a=s
      · subst a
        rw [Array.getElem?_setIfInBounds]
        split
        · split <;> rfl
        · exact ih
      · rw [Array.getElem?_setIfInBounds,if_neg (Fast.diff_index on hs eq)]
        exact ih
    · exact ih

@[noinline] def sparse {α : Type} (f : Sq → α) (l : List Sq) : Box α :=
  let v := fill f l
  ⟨fun s => if inside s then
      match v[index s]?.join with
      | some a => a
      | none => f s
    else f s⟩

theorem sparse_eq {α : Type} (f : Sq → α) (l : List Sq) :
    (sparse f l).run=f := by
  funext s
  simp only [sparse]
  split
  · next yes =>
    have on : s∈squares := by simpa [inside,mem_squares] using yes
    have h := fill_ok f l on
    cases m : (fill f l)[index s]?.join with
    | none => rfl
    | some y => rw [m] at h; exact h
  · rfl

def Supported (q : Pos) (order : List Sq) (r : Residual) :=
  ∀ s z, Held r q s z → s∈order

def SupportedRow (w : Fast.Work) :=
  ∀ d e k, Supported w.q (scanOrder w.tg) (initialMask d w.tg (unpack e) w.q w.l k)

theorem support (tg : Targets) (cs : Option Bool) :
    SupportedRow ⟨cs,position tg,identities tg,actual (position tg) (identities tg)⟩ := by
  intro d e k s z held
  have b : (position tg).board s=some (white,z) := held.2.2
  have keep := held.2.1
  cases hit : holder tg s with
  | none => simp [position,hit] at b
  | some a =>
    obtain ⟨mem,kind,ht⟩ := named hit
    simp [position,hit,ht] at b
    subst kind
    have no : ¬(a.2=1 ∧ z≠pawn) := by
      simp [initialMask,position,identities,hit,ht] at keep
      exact fun h => h.2 (keep.resolve_left (fun g => g h.1))
    apply List.mem_filterMap.mpr
    refine ⟨a,mem,?_⟩
    simp [actual,find_to held.1 hit ht,no]

variable {q : Pos} {d : Deaths.Table} {r : Residual} {l : Labels} {order : List Sq}

theorem pre_mem (h : Supported q order r) :
    Supported q order (pre d q l r) := by
  unfold pre
  split
  · exact fun s z m => h s z ⟨m.1, (Bool.and_eq_true_iff.mp m.2.1).1,m.2.2⟩
  · exact h

theorem remove_mem (h : Supported q order r) (s : Sq) :
    Supported q order (removeAt r s) :=
  fun t z m => h t z ⟨m.1,(Bool.and_eq_true_iff.mp m.2.1).1,m.2.2⟩

theorem remove_drop {s : Sq} {z : Kind} (h : Held r q s z) :
    Deaths.size (removeAt r s) < Deaths.size r := by
  have sub : (squares.filter (removeAt r s).keep).Sublist (squares.filter r.keep) := by
    change (squares.filter fun t => r.keep t && decide (t≠s)).Sublist _
    simp only [Bool.and_comm (r.keep _)]
    rw [←List.filter_filter]
    exact List.filter_sublist
  exact Nat.lt_of_not_ge fun ge => by
    have eq := sub.eq_of_length_le ge
    have present := List.mem_filter.mpr (show s ∈ squares ∧ r.keep s=true from ⟨h.1,h.2.1⟩)
    rw [←eq] at present
    simp [removeAt] at present

def sweepChanged (d : Deaths.Table) (q : Pos) (l : Labels) : List Sq → Residual → Bool × Residual
  | [],w => (false,w)
  | s::xs,w =>
    if Fast.Peel.removable d q l w s then (true,(sweepChanged d q l xs (removeAt w s)).2)
    else sweepChanged d q l xs w

theorem sweep_eq (xs : List Sq) (h : Supported q order r) :
    let next := Fast.Peel.scanList d q l xs r
    Supported q order next ∧ Deaths.size next≤Deaths.size r ∧
      sweepChanged d q l xs r=(decide (Deaths.size next≠Deaths.size r),next) := by
  induction xs generalizing r with
  | nil => simp [Fast.Peel.scanList,sweepChanged,h]
  | cons a xs ih =>
    simp only [Fast.Peel.scanList,sweepChanged]
    split
    · next yes =>
      obtain ⟨z,held,_⟩ := Fast.Peel.removable_iff.mp yes
      obtain ⟨ok,le,eq⟩ := ih (remove_mem h a)
      have lt := Nat.lt_of_le_of_lt le (remove_drop held)
      exact ⟨ok,Nat.le_of_lt lt,by rw [eq,decide_eq_true (Nat.ne_of_lt lt)]⟩
    · exact ih h

def due (d : Deaths.Table) (q : Pos) (l : Labels) (order : List Sq) (r : Residual) :=
  r.castle || order.any fun s => (Fast.Peel.live r q s).isSome &&
    decide (refCost d.mode (l s).origin < (l s).paid)

theorem due_eq (h : Supported q order r) :
    due d q l order r=Fast.Peel.due d q l r := by
  apply Bool.eq_iff_iff.mpr
  simp only [due,Fast.Peel.due_iff,Outstanding,Active,Bool.or_eq_true,List.any_eq_true,
    Fast.Peel.present,Bool.and_eq_true,decide_eq_true_eq]
  exact or_congr_right
    ⟨fun ⟨s,_,⟨z,m⟩,a⟩ => ⟨s,z,m,a⟩,fun ⟨s,z,m,a⟩ => ⟨s,h s z m,⟨z,m⟩,a⟩⟩

def trial (d : Deaths.Table) (q : Pos) (l : Labels) (order : List Sq) : Nat → Residual → Bool
  | 0,w => !(due d q l order w)
  | n+1,w =>
    let before := pre d q l w
    let next := sweepChanged d q l order before
    if ¬due d q l order next.2 then true
    else if next.1 then trial d q l order n next.2 else false

theorem trial_eq (n : Nat) (h : Supported q order r) :
    trial d q l order n r=Fast.Peel.trial d q l order n r := by
  induction n generalizing r with
  | zero => rw [trial,Fast.Peel.trial,due_eq h]
  | succ n ih =>
    obtain ⟨supported,_,same⟩ := sweep_eq (d:=d) (l:=l) order (pre_mem (d:=d) (l:=l) h)
    simp only [trial,Fast.Peel.trial,same,due_eq supported,ih supported,decide_eq_true_eq]
    split
    · rfl
    · split
      · rfl
      · next double => rw [if_pos (Decidable.byContradiction double)]

#print axioms trial_eq
end Chess.Generator.Scan.Rapid.Origin
