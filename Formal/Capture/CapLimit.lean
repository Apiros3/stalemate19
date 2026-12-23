import CapPipeline
/-! `Metric::visit` stops above the supplied budget. In place of C++
    0x20202020 and 99 this model uses the first disallowed cost, 28.
    No distance observable at the call's cap is changed by this choice
    or by skipping all remaining buckets, even before promotion. -/
namespace Chess.Post.Wave
open Ledger Cpp

def stopAt (cap : Nat) (e : Arc) : Nat → List Sq → Labels → Labels
  | 0,_,d => d
  | n+1,xs,d =>
    let c := best d xs top
    if c≤cap then stopAt cap e n (rest xs d c) (relax e d c (front xs d c))
    else d

def truncated (cap : Nat) (e : Arc) (seed : Labels) : Labels :=
  stopAt cap e 64 squares (store (fun s => min top (seed s)))

variable {xs : List Sq} {e : Arc} {a d : Wave.Labels} {n cap : Nat}

theorem Inv.early (v : Inv e xs d) (stop : cap < best d xs top) :
    Closed e (fun s => min (cap+1) (d s)) := by
  intro s hs t ht
  dsimp only
  by_cases yet : s∈xs
  · have bound : best d xs top ≤ d s := pick yet
    omega
  · have bound := v.edges s hs yet t ht
    omega

theorem Inv.stop (v : Inv e xs d) (fuel : xs.length ≤ n) (lim : cap < top) :
    ∀ t ∈ squares,
      min (cap+1) (stopAt cap e n xs d t)=min (cap+1) (sweep e n xs d t) := by
  induction n generalizing xs d with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro t ht
    by_cases le : best d xs top ≤ cap
    · have lt : best d xs top < top := by omega
      rw [stopAt,sweep,if_pos le,if_pos lt]
      exact ih (v.next rfl) (by have len := smaller lt; omega) _ ht
    · obtain ⟨low,up⟩ := (v.complete fuel (v.early (by omega : cap < best d xs top))
        (fun _ _ => Nat.min_le_right _ _)).2 t ht
      rw [stopAt,if_neg le]
      omega

theorem cut (lim : cap < top) (e : Arc) (seed : Labels) (t : Sq) (ht : t∈squares) :
    min (cap+1) (truncated cap e seed t)=min (cap+1) (visit e seed t) := by
  have v : Inv e squares (store (fun s => min top (seed s))) := by
    rw [stored]
    exact ⟨fun _ h => h,fun _ _ => Nat.min_le_left _ _,fun _ h m => (m h).elim,
      fun _ h m => (m h).elim⟩
  exact v.stop (n:=64) (by decide) lim _ ht

theorem propagate (same : ∀ t ∈ squares, min (cap+1) (a t) = min (cap+1) (d t))
    (e : Arc) (s : Sq) (hs : s∈squares) :
    min (cap+1) (visit e a s) = min (cap+1) (visit e d s) := by
  have bound (x y : Labels) (equal : ∀ t ∈ squares, min (cap+1) (x t) = min (cap+1) (y t)) :
      min (cap+1) (visit e x s) ≤ visit e y s := by
    have fit := (visit_exact e x).1
    apply (visit_exact e y).2 (fun t => min (cap+1) (visit e x t)) _ _ hs
    constructor
    · intro t ht
      have base := fit.seeded _ ht
      have eq := equal t ht
      omega
    · intro i hi t ht
      have edge := fit.closed i hi t ht
      dsimp only
      omega
  have le := bound a d same
  have ge := bound d a (fun t m => (same t m).symm)
  omega

theorem best_eq {α : Type} (cap : Nat) (x y : α → Nat)
    (same : ∀ t, min (cap+1) (x t) = min (cap+1) (y t)) (as : List α) :
    min (cap+1) (best x as top)=min (cap+1) (best y as top) := by
  induction as with
  | nil => rfl
  | cons i xs ih =>
    have eq := same i
    rw [best,best]
    omega

end Chess.Post.Wave

namespace Chess.Post.Capture
open Ledger Cpp Kind Generator.Cpp Reconstruct

def bucket (f : Surface) (cap : Nat) (k : Kind) (file : Nat) :=
  Wave.truncated cap (arc f k) (seed k file)

def promoBucket (f : Surface) (cap : Nat) (s : Sq) :=
  if s.2=0 then Wave.best (fun i => bucket f cap pawn i s) files Wave.top else Wave.top

def limited (f : Surface) (cap : Nat) (s : Sq) (k : Kind) : Tag → Nat
  | none => if k=king ∨ k=pawn then Wave.top
            else Wave.truncated cap (arc f k) (promoBucket f cap) s
  | some o => if k=pawn ∧ (s.2=0 ∨ o.2≠1 ∨ 8≤o.1) then Wave.top
              else bucket f cap k o.1 s

theorem limit_eq (f : Surface) (cap : Nat) (lim : cap≤27) (s : Sq) (hs : s∈squares)
    (k : Kind) (t : Tag) :
    min (cap+1) (limited f cap s k t)=min (cap+1) (rate f s k t) := by
  have bound : cap<Wave.top := by unfold Wave.top; omega
  cases t with
  | some o =>
    rw [limited,rate]
    split
    · rfl
    · exact Wave.cut bound _ _ _ hs
  | none =>
    rw [limited,rate]
    split
    · rfl
    rw [Wave.cut bound _ _ _ hs]
    apply Wave.propagate _ _ _ hs
    intro u hu
    rw [promoBucket,shared]
    split
    · exact Wave.best_eq cap _ _ (fun _ => Wave.cut bound _ _ _ hu) _
    · rfl

theorem fee_cap {row : Raw} {st : GState} {n : Nat} {sub : List Sq}
    {q : Pos} {l : Labels} {cs : Option Bool}
    (size : n=17 ∨ n=18) (h : ThroughPlans q l cs st sub) (p : Printed n st sub cs q l row) :
    captureFee cs q l st row ≤ 27 := by
  have white := h.white
  unfold captureFee
  rw [p.spare]
  unfold Generator.Cpp.State.losses Generator.Cpp.State.a
  omega

#print axioms limit_eq
#print axioms fee_cap
end Chess.Post.Capture
