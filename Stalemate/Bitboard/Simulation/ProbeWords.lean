import Stalemate.Constructive.Lists
import Stalemate.Bitboard.Simulation.ProbeRound
import Stalemate.Bitboard.Loader.ProbeTable
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger Chess.Groups BitSearch.Fast
set_option maxHeartbeats 1300000
set_option maxRecDepth 40000
variable {u w : U} {q : Sq} {p : Sq → Bool} {xs : List Sq}

def Lists (u : U) (xs : List Sq) := ∀ s∈squares, bit u (index s)=true ↔ s∈xs

def Shows (u : U) (p : Sq → Bool) := ∀ s∈squares, bit u (index s)=p s

theorem by_square (h : ∀ s∈squares, bit u (index s)=bit w (index s)) : u=w := by
  apply word_ext
  intro i hi
  have mem := List.mem_range.mpr hi
  rw [←enum] at mem
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  exact h _ (enum_on s hs)

theorem Lists.overlap (rep : Lists u xs) (on : ∀ s∈xs, s∈squares) (view : Shows w p) :
    (u &&& w != 0) = xs.any p := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,List.any_eq_true]
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    apply by_square
    intro s hs
    rw [bit_z,bit_and,view s hs]
    cases b : bit u (index s) with
    | false => rfl
    | true =>
      have : p s≠true := fun yes => no ⟨s,(rep s hs).mp b,yes⟩
      simp [this]
  · rintro ⟨s,h,present⟩ eq
    have hs := on s h
    have b := congrArg (fun a => bit a (index s)) eq
    simp only [bit_and,view s hs,(rep s hs).mpr h,present,bit_z] at b
    contradiction

theorem ndf (nd : xs.Nodup) (p : Sq → Bool) : (xs.filter p).Nodup :=
  List.Pairwise.filter _ nd

private theorem countOne {α : Type} [DecidableEq α] {xs : List α} (s : α) (nd : xs.Nodup) :
    xs.count s = if s∈xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨no,tailNd⟩ := List.nodup_cons.mp nd
    by_cases eq : a=s
    · subst a; simp [List.count_cons,ih tailNd,no]
    · simp [List.count_cons,ih tailNd,eq,Ne.symm eq]

theorem Lists.size (rep : Lists u xs) (on : ∀ s∈xs, s∈squares) (nd : xs.Nodup) :
    pop u=xs.length := by
  rw [Load.Wide.pop_all,←enum,List.filter_map,List.length_map]
  apply List.Perm.length_eq
  rw [List.finite_perm_iff_count]
  intro a
  erw [countOne a (ndf (xs:=bits) (by decide +kernel) (bit u ∘ index)),countOne a nd]
  by_cases hs : a∈squares
  · simp [List.mem_filter,mem_bits,hs,rep _ hs]
  · simp [List.mem_filter,mem_bits,hs,show ¬a∈xs from fun hit => hs (on _ hit)]

theorem Lists.filter (rep : Lists u xs) (view : Shows w p) :
    Lists (u &&& (~~~w)) (xs.filter fun i => !(p i)) := by
  intro s hs
  rw [bit_and,bit_not _ (square_index_bound hs),view s hs,Bool.and_eq_true,List.mem_filter,rep s hs]

theorem Lists.toContains (rep : Lists u xs) : Shows u xs.contains :=
  fun s hs => Bool.eq_iff_iff.mpr ((rep s hs).trans List.contains_iff_mem.symm)

theorem Lists.append {ys : List Sq} (h : Lists u xs) (k : Lists w ys) :
    Lists (u ||| w) (xs++ys) := by
  intro s hs
  rw [bit_or,Bool.or_eq_true,List.mem_append,h _ hs,k _ hs]

theorem Lists.empty : Lists 0 [] := by intro s hs; simp [bit_z]
theorem Lists.unique (hq : q∈squares) : Lists (sq (index q)) [q] := by
  intro s hs
  rw [bit_sq (square_index_bound hq),decide_eq_true_eq,List.mem_singleton]
  exact ⟨fun e => (square_index_unique hq hs e).symm,fun e => e ▸ rfl⟩

#print axioms Lists.size
end BitSearch.Correct.Physical
