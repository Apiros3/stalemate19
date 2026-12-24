import Stalemate.Constructive.Range
import Stalemate.Constructive.Lists
import Stalemate.Bitboard.Model.BitSearch

/-! A pointwise normal form for the actual 16-slot travel loop, including
    the early rejection and the two square substitutions during castling. -/
namespace BitSearch.Correct

def broken (r : Config) (b : Board) (p : Bool) :=
  p && b.flags &&& (if r.cm==1 then 2 else 1) == 0

def joint (cm i : Nat) (p : Bool) :=
  p && (i == 4 || i == (if cm==1 then 7 else 0))

def fromSquare (cm i : Nat) (p : Bool) (s : Nat) :=
  if joint cm i p then
    if i==4 then (if cm==1 then 6 else 2) else (if cm==1 then 5 else 3)
  else s

def corridor (cm a : Nat) :=
  decide (a<64) && (sq a &&& (if cm==1 then 96 else 14)) != 0

def bill (r : Config) (b : Board) (p : Bool) (i : Nat) : Nat :=
  if r.tar[i]! == 64 then 0 else
    let a := b.pos i
    let extra := if p && !joint r.cm i p && corridor r.cm a && a == r.tar[i]! then 2 else 0
    extra + r.cost b i (fromSquare r.cm i p a)

theorem sum_loop (f : Nat → Nat) (d : Nat) (step : Nat → Nat → Id (ForInStep Nat))
    (h : ∀ i z, step i z = .yield (z+f i)) :
    (forIn [:16] d step : Id Nat) = d + ((List.range 16).map f).sum := by
  rw [Std.Range.finite_forIn_eq_forIn_range']
  change (forIn (List.range 16) d step : Id Nat) = _
  generalize List.range 16 = xs
  induction xs generalizing d with
  | nil => simp
  | cons i xs ih =>
    rw [List.forIn_cons,h]
    change (forIn xs (d+f i) step : Id Nat) = _
    rw [ih,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem need_sum (r : Config) (b : Board) (p : Bool) :
    need r b p =
    if broken r b p then 99 else p.toNat + ((List.range 16).map (bill r b p)).sum := by
  by_cases h : broken r b p = true
  · simp only [if_pos h]
    unfold broken at h
    simp only [need, Id.run, pure_bind, bind_pure, h, if_true]
    rfl
  · rw [if_neg h]
    unfold broken at h
    simp only [need, Id.run, pure_bind, bind_pure, if_neg h]
    apply sum_loop
    intro i z
    cases tag : r.tar[i]! == 64
    · cases p
      · simp [tag, bill, joint,fromSquare]
      · cases king : i == 4
        · cases rook : i == (if r.cm==1 then 7 else 0)
          · simp only [bill,tag,joint,king,rook,fromSquare,corridor, Bool.true_and,
              Bool.false_or, Bool.not_false, Bool.false_eq_true, if_true, if_false]
            split <;> split <;> simp [Nat.add_assoc]
          · simp only [bill,tag,joint,king,rook,fromSquare,Bool.true_and,
              Bool.false_or,Bool.not_true,Bool.false_eq_true,Bool.false_and,if_false,if_true,Nat.zero_add]
            rfl
        · simp only [bill,tag,joint,king,fromSquare,Bool.true_and,
              Bool.true_or,Bool.not_true,Bool.false_eq_true,Bool.false_and,if_false,if_true,Nat.zero_add]
          rfl
    · simp only [bill,tag,if_true,Nat.add_zero];rfl
#print axioms need_sum
end BitSearch.Correct

namespace BitSearch.Correct
private theorem sum_delta (f g : Nat → Nat) (i : Nat) (xs : List Nat)
    (nd : xs.Nodup) (hi : i ∈ xs) (same : ∀ j ∈ xs, j ≠ i → f j = g j) :
    (xs.map f).sum + g i = (xs.map g).sum + f i := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨outside,tail⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with rfl|hx
    · have eq : xs.map f=xs.map g := by
        apply List.map_congr_left
        exact fun j hj => same j (List.mem_cons_of_mem _ hj) (by rintro rfl; contradiction)
      rw [eq]
      omega
    · have eq := same a (by simp) (by rintro rfl; contradiction)
      have res := ih tail hx (fun j hj => same j (List.mem_cons_of_mem _ hj))
      omega

/-- Recompute just one term, assuming the arrays for the other fifteen
    identities have the same square and kind. Applies to normal White moves,
    promotions, and a Black capture of one White man. -/
theorem single_delta {r : Config} {b t : Board} {p : Bool} {i : Nat}
    (h : broken r b p = false) (h' : broken r t p = false) (hi : i < 16)
    (stable : ∀ j < 16, j ≠ i → b.pos j = t.pos j ∧ b.kind j = t.kind j) :
    need r t p = need r b p - bill r b p i + bill r t p i := by
  have eq := sum_delta (bill r b p) (bill r t p) i (List.range 16)
    List.finite_nodup_range (List.mem_range.mpr hi) (by
      intro j hj ne
      obtain ⟨s,k⟩ := stable j (List.mem_range.mp hj) ne
      simp only [bill,Config.cost,s,k])
  have lo : bill r b p i ≤ ((List.range 16).map (bill r b p)).sum := by
    obtain ⟨xs,ys,hr⟩ := List.append_of_mem (List.mem_range.mpr hi)
    rw [hr,List.map_append,List.map_cons]
    generalize xs.map _ = vs
    induction vs with
    | nil => rw [List.nil_append,List.sum_cons]; omega
    | cons a vs ih => rw [List.cons_append,List.sum_cons]; omega
  simp only [need_sum,h,h',Bool.false_eq_true,if_false]
  omega

#print axioms single_delta
end BitSearch.Correct
