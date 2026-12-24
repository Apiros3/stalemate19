import Stalemate.Bitboard.Traversal.BitRun
import Stalemate.Search.Indexed.IndexedFiles

/-! Wiring of variant retries and the interrupted pass to the original
    verified criterion. "load" is the exact BitSearch configuration for
    each 23-field variant, including its proposed potential. -/
namespace BitSearch.Correct
open Chess.Cpp
attribute [local irreducible] BitSearch.run

def Agreement (cfg : Config) (r : Chess.Cpp.Config) (hash : Node → Nat) (n : Nat) : Prop :=
  if n=18 then
    ∃ rel table, Begin cfg r rel Chess.white 9 9 ∧ Local ⟨cfg,false,1500000⟩ r rel ∧
      CachedLocal ⟨cfg,true,0⟩ r rel (MemoDFS.policy r hash 15) table ∧
      table (Array.replicate 32768 none) (MemoDFS.empty (MemoDFS.policy r hash 15))
  else ∃ rel, Begin cfg r rel Chess.black 8 9 ∧ Begin cfg r rel Chess.white 8 8 ∧
      Local ⟨cfg,false,0⟩ r rel

abbrev Row := Array Int

def exhaustive (load : Row → Config) (plies : Nat) (memo : Bool) : List Row → Answer
  | [] => ⟨false,0⟩
  | x::xs =>
    let z := BitSearch.run (load x) plies memo 0
    orElseRun ⟨z.1 == 1,z.2⟩ (fun _ => exhaustive load plies memo xs)

def limited (load : Row → Config) : List Row → Nat → Option Answer
  | [],_ => some ⟨false,0⟩
  | x::xs,q =>
    MemoDFS.resume q (decode (BitSearch.run (load x) 18 false (1500000-q))) (limited load xs)

def restart (load : Row → Config) (x : Row) (n : Nat) : Answer :=
  if n=18 then
    match limited load (alternatives x) 1500000 with
    | some z => z
    | none => exhaustive load 18 true (alternatives x)
  else exhaustive load 17 false (alternatives x)

variable {load : Row → Config} {pot : Row → Potential} {hash : Node → Nat}
  {xs : List Row} {x : Row}

def Covers (load : Row → Config) (pot : Row → Potential) (hash : Node → Nat)
    (xs : List Row) (n : Nat) := ∀ x ∈ xs, Agreement (load x) (fromInput x (pot x)) hash n

theorem odd_eq (h : Covers load pot hash xs 17) :
    exhaustive load 17 false xs = evaluate.loop pot 17 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have one := h x (by simp)
    rw [Agreement,if_neg (by decide)] at one
    obtain ⟨rel,b,w,law⟩ := one
    rw [exhaustive,evaluate.loop,odd law b w,Indexed.run_eq]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    generalize Chess.Cpp.run _ _ = z
    cases z with
    | mk found nodes => cases found <;> rfl

theorem memo_eq (h : Covers load pot hash xs 18) :
    exhaustive load 18 true xs = MemoDFS.cachedList pot hash 15 18 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have one := h x (by simp)
    rw [Agreement,if_pos rfl] at one
    obtain ⟨rel,table,w,_,law,empty⟩ := one
    rw [exhaustive,MemoDFS.cachedList,even_cached law w empty,Indexed.cachedRun_eq]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    generalize MemoDFS.cachedRun _ _ _ _ = z
    cases z with
    | mk found nodes => cases found <;> rfl

private theorem resume_congr (x : Option Answer) (a b : Nat → Option Answer) (q : Nat)
    (agree : ∀ k ≤ q, a k = b k) : MemoDFS.resume q x a = MemoDFS.resume q x b := by
  cases x with
  | none => rfl
  | some v => simp only [MemoDFS.resume,agree (q-v.nodes) (Nat.sub_le _ _)]

theorem limited_eq (h : Covers load pot hash xs 18) {q : Nat} (small : q ≤ 1500000) :
    limited load xs q = MemoDFS.earlyList pot 18 xs q := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    have one := h x (by simp)
    rw [Agreement,if_pos rfl] at one
    obtain ⟨rel,table,w,law,_⟩ := one
    rw [limited,MemoDFS.earlyList,even_cut law w (by omega),Nat.sub_sub_self small]
    apply resume_congr
    intro k hk
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (Nat.le_trans hk small)

theorem restart_eq {n : Nat} (size : n=17 ∨ n=18)
    (h : Covers load pot hash (alternatives x) n) :
    restart load x n = Indexed.restart pot hash 15 1500000 x n := by
  rw [Indexed.restart_eq,restart,MemoDFS.restart]
  rcases size with rfl|rfl
  · rw [if_neg (by decide),if_neg (by decide),odd_eq h]
    rfl
  · rw [if_pos rfl,if_pos rfl,limited_eq h (Nat.le_refl _),memo_eq h]
    cases MemoDFS.earlyList _ _ _ _ <;> rfl

theorem files {n : Nat} (size : n=17 ∨ n=18)
    (h : ∀ x ∈ xs, Covers load pot hash (alternatives x) n) :
    (xs.all fun x => !(restart load x n).found) = Indexed.rejected n xs pot hash := by
  apply Bool.eq_iff_iff.mpr
  simp only [Indexed.rejected,List.all_eq_true]
  constructor <;> intro f x hx <;> specialize f x hx
  · rwa [restart_eq size (h x hx)] at f
  · rwa [restart_eq size (h x hx)]

#print axioms restart_eq
#print axioms files
end BitSearch.Correct
