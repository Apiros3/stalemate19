import Stalemate.Search.Survivors.SearchChain

/-! The nine layers of Geometry::search in survive.h. Store distance 99
    for unseen squares. At layer n the previous frontier consists of the
    squares whose distance is exactly n. Each destination is set once. -/
namespace Chess.Cpp.Survivor
open Ledger Generator.Cpp Deaths
open scoped Deaths.FiniteTests
noncomputable section

def levels (startSq : Sq) (edge : Sq → Sq → Prop) [DecidableRel edge] : Nat → Sq → Nat
  | 0, s => if s=startSq then 0 else 99
  | n+1, t =>
    let prior := levels startSq edge n
    if prior t ≠ 99 then prior t
    else if ∃ s ∈ squares, prior s=n ∧ edge s t then n+1 else 99

variable {a s t : Sq} {edge : Sq → Sq → Prop} [DecidableRel edge] {m n : Nat}

theorem seen (hit : levels a edge n s ≠ 99) (le : n ≤ m) :
    levels a edge m s = levels a edge n s := by
  induction le with
  | refl => rfl
  | step _ ih => rw [levels]; rw [ih,if_pos hit]

theorem range_level (a : Sq) (edge : Sq → Sq → Prop) [DecidableRel edge] (n : Nat) (s : Sq) :
    levels a edge n s = 99 ∨ levels a edge n s ≤ n := by
  induction n with
  | zero => rw [levels]; split <;> omega
  | succ n ih =>
    rw [levels]
    split
    · omega
    · split
      · exact .inr (Nat.le_refl _)
      · exact .inl rfl

theorem frontier (le : n ≤ m) (eq : levels a edge m s=n) (small : n<9) :
    levels a edge n s=n := by
  induction le with
  | refl => exact eq
  | @step m lt ih =>
    apply ih
    rw [levels] at eq
    split at eq
    · exact eq
    · change n ≤ m at lt
      split at eq
      · rw [←eq] at lt; exact (Nat.not_succ_le_self m lt).elim
      · exact False.elim ((show ¬99 < 9 by decide) (eq.symm ▸ small))

theorem relax (hs : s ∈ squares) (e : edge s t) (low : levels a edge 9 s < 9) :
    levels a edge 9 t ≤ levels a edge 9 s + 1 := by
  generalize eq : levels a edge 9 s = n at low ⊢
  have f := frontier (Nat.le_of_lt low) eq low
  have paid : levels a edge (n+1) t ≤ n+1 := by
    have w := range_level a edge n t
    rw [levels]
    split
    · omega
    · rw [if_pos ⟨s,hs,f,e⟩]; exact Nat.le_refl _
  rw [seen (by omega : levels a edge (n+1) t ≠ 99) (show n+1 ≤ 9 by omega)]
  exact paid

attribute [local irreducible] levels

def edgeOK (obs : Sq → Sq → Bool) (a s t : Sq) : Prop :=
  OfficerStep (baseKind a.1) s t ∧ obs a t=false ∧
    ∀ u ∈ squares, between s t u=true → obs a u=false

instance (obs : Sq → Sq → Bool) (a : Sq) : DecidableRel (edgeOK obs a) :=
  fun s t => by unfold edgeOK OfficerStep; infer_instance

def build (cs : Option Bool) (obs : Sq → Sq → Bool) : Deaths.Table where
  mode := cs
  obstacle := obs
  path := fun a => levels (refSquare cs a) (edgeOK obs a) 9

theorem built (cs : Option Bool) (obs : Sq → Sq → Bool) : Geometry (build cs obs) := by
  unfold build
  constructor
  · intro i _
    change levels (refSquare cs i) (edgeOK obs i) 9 (refSquare cs i)=0
    have init : levels (refSquare cs i) (edgeOK obs i) 0 (refSquare cs i)=0 := by
      rw [levels,if_pos rfl]
    exact (seen (by omega : levels (refSquare cs i) (edgeOK obs i) 0 (refSquare cs i) ≠ 99)
      (by decide : 0 ≤ 9)).trans init
  · intro i _ _ s t step clear small
    exact relax (a:=refSquare cs i) (edge:=edgeOK obs i) (s:=s) (t:=t) step.1 ⟨step,clear⟩ small

/-- Home pawns and home officers, omitting the castling pair and officers
    already charged to return. Never treat the moving man as his own
    obstacle. For every moving man this removes no fixed square. -/
def fixed (cs : Option Bool) (tg : Targets) (extra : Sq → Bool) (b : Sq) :=
  Home cs tg extra b ∧ involved cs b=false

instance (cs : Option Bool) (tg : Targets) (extra : Sq → Bool) (b : Sq) :
    Decidable (Home cs tg extra b) := by unfold Home; infer_instance

/-- Every possible wall comes from an origin on the finite starting array. -/
local instance (cs : Option Bool) (tg : Targets) (extra : Sq → Bool) (a u : Sq) :
    Decidable (∃ b, b≠a ∧ fixed cs tg extra b ∧ u=refSquare cs b) := by
  unfold fixed
  apply decidable_of_iff (∃ b ∈ origins, b≠a ∧
    (Home cs tg extra b ∧ involved cs b=false) ∧ u=refSquare cs b)
  exact ⟨fun ⟨b,_,h⟩ => ⟨b,h⟩,fun ⟨b,h⟩ => ⟨b,h.2.1.1.1,h⟩⟩

def walls (cs : Option Bool) (tg : Targets) (extra : Sq → Bool) (a u : Sq) : Bool :=
  decide (∃ b, b≠a ∧ fixed cs tg extra b ∧ u=refSquare cs b)

theorem moving_walls {cs : Option Bool} {tg : Targets} {extra : Sq → Bool}
    {u : Sq} {z : Kind} (named : tg a=some ⟨s,z⟩)
    (go : refSquare cs a≠s ∨ lane cs a=true ∨ extra a=true) :
    walls cs tg extra a u=true ↔ ∃ b, fixed cs tg extra b ∧ u=refSquare cs b := by
  rw [walls,decide_eq_true_eq]
  constructor
  · rintro ⟨b,_,good⟩; exact ⟨b,good⟩
  · rintro ⟨b,good⟩
    refine ⟨b,?_,good⟩
    rintro rfl
    obtain ⟨⟨_,off,stay,k,dest,_⟩,_⟩ := good.1
    rw [named] at dest
    cases dest
    simp [off,stay] at go

def cppPaths : Paths where
  empty := fun cs => build cs (fun _ _ => false)
  paths := fun cs tg e => build cs (walls cs tg (unpack e))

theorem valid_cppPaths {q : Pos} {l : Labels} {cs : Option Bool}
    (v : Valid 5 q.board l) : ValidPaths cppPaths q l cs := by
  refine ⟨⟨rfl,built _ _,?_⟩,⟨rfl,built _ _,?_⟩⟩
  · intro _ _ _ _ hit; contradiction
  · intro i _ u _ hit
    change walls cs (actual q l) (unpack (realMask cs q l)) i u=true at hit
    rw [mask_read v,walls,decide_eq_true_eq] at hit
    obtain ⟨b,ne,⟨home,off⟩,same⟩ := hit
    refine ⟨b,ne,home,same,?_⟩
    change involved cs b=true → _
    rw [off]; simp

theorem candidate {q : Pos} {l : Labels} {cs : Option Bool} {ms : List Move}
    {n : Nat} (size : n=17 ∨ n=18) (pl : Plans cs (startAt n) birth ms q l)
    (playOk : play (startAt n) ms=some q) (len : 2 ≤ ms.length)
    (limit : ms.length ≤ n) (turn : q.turn=white) (mate : stale q=true) :
    ∃ s sub, InitialGuards (cppPaths.empty cs) q l ∧
      ReadyRow n (cppPaths.paths cs (actual q l)) q l cs s sub := by
  obtain ⟨s,sub,g,next⟩ := produces size pl playOk len limit turn mate
  obtain ⟨empty,paths⟩ := valid_cppPaths (cs:=cs) g.through.actual.ok.valid
  have ready := next _ paths
  exact ⟨s,sub,ready.initial _ empty,ready⟩

/-- A direct entry point from the ordinary legal-move interpreter. -/
theorem candidate_of_play {q : Pos} {ms : List Move} {n : Nat}
    (size : n=17 ∨ n=18) (playOk : play (startAt n) ms=some q)
    (len : 2 ≤ ms.length) (limit : ms.length ≤ n) (turn : q.turn=white)
    (mate : stale q=true) :
    ∃ l cs s sub, Plans cs (startAt n) birth ms q l ∧
      InitialGuards (cppPaths.empty cs) q l ∧
      ReadyRow n (cppPaths.paths cs (actual q l)) q l cs s sub := by
  obtain ⟨l,history⟩ := trace_of_play 5 birth playOk
  obtain ⟨cs,pl⟩ := plans_of_trace history
  obtain ⟨s,sub,i,r⟩ := candidate size pl playOk len limit turn mate
  exact ⟨l,cs,s,sub,pl,i,r⟩

theorem checked_paths {n : Nat} {rows : List Raw} {pot : Raw → Potential}
    {hash : Node → Nat} (r : Remaining n cppPaths rows pot hash) :
    Batch n cppPaths rows pot hash :=
  ⟨r, fun _ _ _ _ _ g => valid_cppPaths g.through.actual.ok.valid⟩

theorem minimum_of_archives {odd even : List Raw} {u v : Raw → Potential}
    {a b : Node → Nat} (oddOK : Remaining 17 cppPaths odd u a)
    (evenOK : Remaining 18 cppPaths even v b) : LeastStalemate 19 :=
  minimum_of_batches (checked_paths oddOK) (checked_paths evenOK)

#print axioms candidate_of_play
#print axioms minimum_of_archives
end
end Chess.Cpp.Survivor
