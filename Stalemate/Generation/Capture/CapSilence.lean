import Stalemate.Generation.Capture.CapFold

namespace Chess.Post.Fold
open Ledger Cpp Cpp.Victim Cpp.Deaths Cpp.Survivor Reconstruct Kind
noncomputable section
attribute [local irreducible] levels

def EqualOn (p q : Pos) (r : Residual) := ∀ s, r.keep s=true → p.board s=q.board s

variable {p q : Pos} {l : Labels} {a s : Sq} {k : Kind} {tg : Targets}
    {cs : Option Bool} {d : Deaths.Table} {ex : Sq → Bool} {left : Nat} {spare : Int}
    {r w : Residual}

theorem kept (q : Pos) (l : Labels) (d : Deaths.Table) (tg : Targets) (ex : Sq → Bool)
    (left : Nat) : EqualOn (board q l) q (initialMask d tg ex q l left) := by
  intro s member
  cases e : q.board s with
  | none => simp [initialMask,e] at member
  | some y =>
    obtain ⟨c,k⟩ := y
    simp [initialMask,e] at member
    have no : ¬((l s).origin.2=1 ∧ k=queen) := by
      rintro ⟨h,rfl⟩
      simp [h] at member
    simp [board,e,asRook,no]

theorem EqualOn.sub (h : EqualOn p q r) (sm : ∀ s, w.keep s=true → r.keep s=true) :
    EqualOn p q w := fun s m => h _ (sm s m)

theorem EqualOn.held (h : EqualOn p q r) : Held r p=Held r q := by
  funext s z
  by_cases here : r.keep s=true
  · rw [Held,Held,h s here]
  · simp [Held,here]

/-- Transport Boolean branches between potentially different decision
    procedures on equivalent tests. -/
private theorem branch_eq {α : Sort _} {a b : Prop} {u v w x : α}
    {da : Decidable a} {db : Decidable b} (test : a=b) (yes : u=w) (no : v=x) :
    @ite α a da u v = @ite α b db w x :=
  @ite_congr α a b u v w x da db test (fun _ => yes) (fun _ => no)

theorem EqualOn.mark (h : EqualOn p q r) (d : Deaths.Table) (ex : Sq → Bool) (l : Labels) :
    Survivor.mark d ex p l r=Survivor.mark d ex q l r := by
  funext s
  unfold Survivor.mark
  apply branch_eq
  · rw [h.held]
  · rfl
  · rfl

theorem EqualOn.before (h : EqualOn p q r) (d : Deaths.Table) (l : Labels) :
    prepare d p l r=prepare d q l r ∧ EqualOn p q (prepare d q l r) := by
  constructor
  · unfold prepare
    apply branch_eq
    · simp only [PeelCastle,h.held]
    · rfl
    · rfl
  · unfold prepare
    split
    · exact h.sub (fun _ hm => ((Bool.and_eq_true ..).mp hm).1)
    · exact h

theorem EqualOn.scan_eq (h : EqualOn p q r) (d : Deaths.Table) (l : Labels) (order : List Sq) :
    Deaths.scan d p l order r=Deaths.scan d q l order r ∧ EqualOn p q (Deaths.scan d q l order r) := by
  induction order generalizing r with
  | nil => exact ⟨rfl,h⟩
  | cons a xs ih =>
    have test : CanRemove d p l r a ↔ CanRemove d q l r a := by
      simp only [CanRemove,Predecessor,NoMan,h.held]
    simp only [Deaths.scan]
    split
    · next yes =>
      rw [if_pos (test.mp yes)]
      exact ih (h.sub (w:=removeAt r a) (fun _ hm => ((Bool.and_eq_true ..).mp hm).1))
    · next no =>
      rw [if_neg (mt test.mpr no)]
      exact ih h

theorem EqualOn.run (h : EqualOn p q r) (d : Deaths.Table) (l : Labels) (order : List Sq)
    (n : Nat) : trySet d p l order n r=trySet d q l order n r := by
  induction n generalizing r with
  | zero =>
    apply Bool.eq_iff_iff.mpr
    simp only [trySet,Outstanding,h.held,decide_eq_true_eq]
  | succ n ih =>
    obtain ⟨before,mid⟩ := h.before d l
    obtain ⟨pass,out⟩ := mid.scan_eq d l order
    simp only [trySet,before,pass]
    apply branch_eq
    · simp only [before,pass,Outstanding,out.held]
    · rfl
    · rw [ih out]

attribute [local irreducible] trySet
theorem trial_eq (cs : Option Bool) (q : Pos) (l : Labels) :
    trial cs (board q l) l=trial cs q l := by
  funext e left
  unfold trial probe
  simp only [actual_eq,tables_eq,sig,forced,forced_eq,bill,init,scan_order]
  split
  · have h := kept q l (cppPaths.paths cs (actual q l) e)
      (actual q l) (unpack e)
      (Keys.spend (signature q l) cs + left + 2 * forced cs (actual q l) +
       2 * pop e - survivorBill (cppPaths.paths cs (actual q l) e) (unpack e) (actual q l))
    unfold forced at h
    rw [h.mark]
    exact h.run _ _ _ _
  · rfl

theorem write_eq (d : Deaths.Table) (room : Nat) (tg : Targets) (s : Sq) (ids : List Sq) (b : Nat) :
    Victim.write d room (targets tg) s ids b=Victim.write d room tg s ids b := by
  induction ids generalizing b with
  | nil => rfl
  | cons i xs ih => simp only [Victim.write,missing_eq,ih]

theorem update_eq (cost : Costs) (d : Deaths.Table) (tg : Targets) (a b : Nat) :
    update cost d (targets tg) a b=update cost d tg a b := by
  simp only [update,write_eq]

theorem one_eq (cs : Option Bool) (tg : Targets) (f : Nat → Nat → Bool) (b e : Nat) (c : Costs) :
    Victim.one cs (targets tg) f b e c=Victim.one cs tg f b e c := by
  simp only [Victim.one,needed,charges,grid_eq,update_eq]

theorem sweep_eq (cs : Option Bool) (tg : Targets) (f : Nat → Nat → Bool)
    (b home n e : Nat) (c : Costs) :
    sweep cs (targets tg) f b home n e c=sweep cs tg f b home n e c := by
  induction n generalizing e c with
  | zero => rfl
  | succ n ih => simp only [sweep,one_eq,ih]

theorem price_eq (cs : Option Bool) (tg : Targets) (f : Nat → Nat → Bool) (b : Nat) :
    prices cs (targets tg) f b=prices cs tg f b := by
  rw [prices,prices,optional_eq,sweep_eq]

theorem result_eq (cs : Option Bool) (q : Pos) (l : Labels) (s : Int) :
    result cs (board q l) l s=result cs q l s := by
  simp only [result,actual_eq,trial_eq,price_eq]
  apply branch_eq
  · simp only [guards]
  · rfl
  · rfl

theorem surface_eq (cs : Option Bool) (q : Pos) (l : Labels) (s : Int) :
    surface cs (board q l) l s=surface cs q l s := by
  simp only [surface,result_eq,actual_eq,stationary_eq]

#print axioms result_eq
#print axioms surface_eq
end
end Chess.Post.Fold
