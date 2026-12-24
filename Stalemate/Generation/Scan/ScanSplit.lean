import Stalemate.Generation.Scan.ScanCombined
/-! Any subproblem may be checked directly or split one pawn farther.
    The proof of the split uses arbitrary callbacks for the two windows.
    No user-supplied list of children or indices is trusted. -/
namespace Chess.Generator.Scan.Split
open Chess.Cpp Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp
structure Work where
  sh : Bool × Nat
  done : List Int
  todo : List Sq
  state : Pawnset.State

def first (sh : Bool × Nat) : Work := ⟨sh,[],pawns,{rem:=sh.2}⟩

def finish (odd even : CheckRow) (sh : Bool × Nat) (slots : List Int) :=
  modes.all fun cs =>
    (squares.filter fun k => decide
      (k ∉ Pawnset.taken slots ∧ sh.2 + trip officerDistance cs k (4,0) king ≤ 9)).all
      (Joint.kingStep odd even sh slots cs)

def run (odd even : CheckRow) (w : Work) :=
  scanCalls w.sh.1 w.todo w.state fun tail => finish odd even w.sh (w.done ++ tail)

def children (w : Work) : List Work :=
  let s := w.state
  match w.todo with
  | [] => [w]
  | a::ids =>
    if s.miss ≤ 9 ∧ s.d+s.e ≤ 9 then
      (Pawnset.choices a s.rem s.prom).flatMap fun c =>
        if Pawnset.pcost a c ≤ s.rem ∧ (0≤c → Keys.dest c ∉ s.used)
        then [⟨w.sh,w.done++[c],ids,s.next w.sh.1 a c⟩] else []
    else []

theorem divide (odd even : CheckRow) (w : Work) :
    (children w).all (run odd even) = run odd even w := by
  rcases w with ⟨sh,xs,_|⟨a,ids⟩,s⟩
  · simp [children]
  · simp only [children,run,flat,scanCalls]
    split
    · rw [flat]
      congr 1
      funext c
      split <;> simp [run]
    · rfl

def layer : Nat → Work → List Work
  | 0, w => [w]
  | d+1, w => (children w).flatMap (layer d)

theorem combine (odd even : CheckRow) (depth : Nat) (w : Work) :
    (layer depth w).all (run odd even) = run odd even w := by
  induction depth generalizing w with
  | zero => simp [layer]
  | succ d ih => simp only [layer,flat,ih,divide]

def verified := run (verify 17) (verify 18)

theorem merge {w : Work} (h : ∀ z ∈ children w, verified z=true) : verified w=true :=
  (divide _ _ _).symm.trans (List.all_eq_true.mpr h)

theorem initial (sh : Bool × Nat) :
    verified (first sh) = Joint.checkPart (verify 17) (verify 18) sh := rfl

theorem minimum (depth : Bool × Nat → Nat)
    (h : ∀ sh ∈ batches, ∀ z ∈ layer (depth sh) (first sh), verified z=true) :
    LeastStalemate 19 := by
  apply Joint.parts
  intro sh mem
  rw [←initial,verified,←combine _ _ (depth sh)]
  exact List.all_eq_true.mpr (h sh mem)

/-- Stable zero-based path in the family of batches and their child lists. -/
def descend (w : Work) : List Nat → Option Work
  | [] => some w
  | i::is => (children w)[i]?.bind fun z => descend z is

def select (batch : Nat) (path : List Nat) :=
  batches[batch]?.bind fun sh => descend (first sh) path

def good (batch : Nat) (path : List Nat) :=
  match select batch path with
  | none => false
  | some w => verified w

theorem good_ok {batch : Nat} {path : List Nat} (ok : good batch path=true) :
    ∃ w, select batch path=some w ∧ verified w=true := by
  unfold good at ok
  split at ok
  · contradiction
  · exact ⟨_,by assumption,ok⟩

theorem descend_append (w : Work) (path tail : List Nat) :
    descend w (path ++ tail) = (descend w path).bind (fun z => descend z tail) := by
  induction path generalizing w with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append,descend]
    cases (children w)[i]? with
    | none => rfl
    | some z => exact ih z

theorem child_at {batch : Nat} {path : List Nat} {w : Work}
    (atW : select batch path=some w) (i : Nat) :
    select batch (path++[i]) = (children w)[i]? := by
  unfold select at *
  cases h : batches[batch]? with
  | none => simp [h] at atW
  | some sh =>
    simp [h] at atW
    simp [descend_append,atW,descend]

theorem gather {batch : Nat} {path : List Nat} {w : Work}
    (atW : select batch path=some w)
    (h : ∀ i : Fin (children w).length, good batch (path++[i.val])=true) :
    good batch path=true := by
  simp only [good,atW]
  apply merge
  intro z mem
  obtain ⟨i,e⟩ := List.mem_iff_get.mp mem
  specialize h i
  rw [good,child_at atW,List.getElem?_eq_getElem i.isLt] at h
  subst z
  exact h

theorem complete (h : ∀ i : Fin batches.length, good i.val []=true) :
    LeastStalemate 19 := by
  apply Joint.parts
  intro sh mem
  obtain ⟨i,e⟩ := List.mem_iff_get.mp mem
  specialize h i
  rw [good,select,List.getElem?_eq_getElem i.isLt] at h
  subst sh
  exact h
#print axioms gather
#print axioms complete

#print axioms divide
#print axioms minimum
end Chess.Generator.Scan.Split
