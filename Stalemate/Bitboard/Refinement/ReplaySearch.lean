import Stalemate.Bitboard.Refinement.BoardInvariant
/-! Fast.run, quota restart, both roots, and the full batch criterion.
    The board fields are needed on original one-move reachability only. -/
namespace BitSearch.Fast
open BitSearch.Correct
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

def startFrame (r : Config) (c w a : Nat) : Frame :=
  ⟨init,c,w,a,0,r.cm != 0,r.extra,(a:Int)+2*(2*((a:Int)-pop r.missing)+r.extra)-r.base⟩

theorem root_eq {opt : Run} {c w a : Nat} (hr : RowMask opt.r)
    (h : Maintained opt (startFrame opt.r c w a)) (hc : c=0 ∨ c=1) (prior : Nat) :
    root opt c w a prior = BitSearch.root opt c w a prior :=
  go_eq hr h hc (w+a) (initialAcc opt prior) rfl

def options (r : Config) (n : Nat) (memo : Bool) :=
  Run.mk r memo (if n==18 && !memo then 1500000 else 0)

def LayoutRun (r : Config) (n : Nat) (memo : Bool) :=
  let opt := options r n memo
  if n=18 then Maintained opt (startFrame r 0 9 9)
  else Maintained opt (startFrame r 1 (n/2) ((n+1)/2)) ∧
    Maintained opt (startFrame r 0 (n/2) (n/2))

attribute [local irreducible] root BitSearch.root

theorem run_eq {r : Config} {n : Nat} {memo : Bool} (hr : RowMask r)
    (h : LayoutRun r n memo) (prior : Nat) :
    run r n memo prior = BitSearch.run r n memo prior := by
  let o := options r n memo
  change (if n=18 then Maintained o (startFrame r 0 9 9) else _) at h
  by_cases e : n=18
  · rw [if_pos e] at h
    have first := root_eq (opt:=o) hr h (.inl rfl) prior
    unfold o options at first
    simp only [run,BitSearch.run,show (n==18)=true by simp [e],
      show (n != 18)=false by simp [e],Bool.false_and,Bool.false_eq_true,if_false,if_true] at first ⊢
    rw [first]
  · rw [if_neg e] at h
    have first := root_eq (opt:=o) hr h.1 (.inr rfl) prior
    have second := root_eq (opt:=o) hr h.2 (.inl rfl)
    unfold o options at first second
    simp only [run,BitSearch.run,show (n==18)=false by simp [e],
      Bool.false_and,Bool.false_eq_true,if_false] at first second ⊢
    rw [first,second]

theorem setup_run {g : Geo} {xs : Array Int} {n : Nat} {memo : Bool}
    (h : LayoutRun (setup g xs) n memo) (prior : Nat) :
    run (setup g xs) n memo prior = BitSearch.run (setup g xs) n memo prior :=
  run_eq (rowMask_setup g xs) h prior

#print axioms setup_run
open Chess.Cpp
attribute [local irreducible] run BitSearch.run

def fastAll (load : Row → BitSearch.Config) (plies : Nat) (memo : Bool) : List Row → Answer
  | [] => ⟨false,0⟩
  | x::xs =>
    let z := run (load x) plies memo 0
    orElseRun ⟨z.1 == 1,z.2⟩ (fun _ => fastAll load plies memo xs)

def fastLimited (load : Row → BitSearch.Config) : List Row → Nat → Option Answer
  | [],_ => some ⟨false,0⟩
  | x::xs,q =>
    MemoDFS.resume q (decode (run (load x) 18 false (1500000-q))) (fastLimited load xs)

def fastRestart (load : Row → BitSearch.Config) (x : Row) (n : Nat) : Answer :=
  if n=18 then
    match fastLimited load (alternatives x) 1500000 with
    | some z => z
    | none => fastAll load 18 true (alternatives x)
  else fastAll load 17 false (alternatives x)

def fastCheck {n} (b : Chess.Verification.Batch n) (load : Row → BitSearch.Config) :=
  Victim.Exec.checkFiles b.rows b.prices b.bids &&
    (b.rows.all fun x => !(fastRestart load x n).found)

def Cases (load : Row → BitSearch.Config) (n : Nat) (xs : List Row) :=
  ∀ x ∈ xs, RowMask (load x) ∧ LayoutRun (load x) n false ∧ (n=18 → LayoutRun (load x) n true)

def Fields {n} (b : Chess.Verification.Batch n) (load : Row → BitSearch.Config) :=
  ∀ x ∈ b.rows, Cases load n (alternatives x)

variable {load : Row → BitSearch.Config} {xs : List Row} {n : Nat}

theorem fastAll_eq {memo : Bool} (mem : memo=true → n=18) (h : Cases load n xs) :
    fastAll load n memo xs = exhaustive load n memo xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨mask,reg,cache⟩ := h x (by simp)
    have good : LayoutRun (load x) n memo := by
      cases memo
      · exact reg
      · exact cache (mem rfl)
    rw [fastAll,exhaustive,run_eq mask good,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem fastLimited_eq (h : Cases load 18 xs) : fastLimited load xs = limited load xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨mask,reg,_⟩ := h x (by simp)
    funext q
    rw [fastLimited,limited,run_eq mask reg,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem fastRestart_eq {x : Row} (size : n=17 ∨ n=18)
    (h : Cases load n (alternatives x)) :
    fastRestart load x n = restart load x n := by
  rcases size with rfl|rfl
  · simp only [fastRestart,restart,show ¬17=18 by decide,if_false,
      fastAll_eq (memo:=false) (by decide) h]
  · simp only [fastRestart,restart,if_true,fastLimited_eq h,
      fastAll_eq (memo:=true) (by decide) h]
    cases limited load (alternatives x) 1500000 <;> rfl

theorem fastCheck_eq {b : Chess.Verification.Batch n} (size : n=17 ∨ n=18)
    (h : Fields b load) : fastCheck b load = bitCheck b load := by
  unfold fastCheck bitCheck
  apply congrArg (fun p => _ && p)
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor <;> intro f x hx <;> specialize f x hx
  · rwa [fastRestart_eq size (h x hx)] at f
  · rwa [fastRestart_eq size (h x hx)]

theorem fast_minimum (odd : Chess.Verification.Batch 17) (even : Chess.Verification.Batch 18)
    (a b : Row → BitSearch.Config)
    (ga : Chess.Post.Configured odd) (gb : Chess.Post.Configured even)
    (ra : Representation odd a) (rb : Representation even b)
    (fa : Fields odd a) (fb : Fields even b)
    (ca : fastCheck odd a = true) (cb : fastCheck even b = true) :
    Chess.LeastStalemate 19 := by
  rw [fastCheck_eq (.inl rfl) fa] at ca
  rw [fastCheck_eq (.inr rfl) fb] at cb
  exact archive_minimum odd even a b ga gb ra rb ca cb

#print axioms fastCheck_eq
#print axioms fast_minimum
end BitSearch.Fast
