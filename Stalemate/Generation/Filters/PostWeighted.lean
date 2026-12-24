import Stalemate.Generation.Filters.PostDistance

/-! Strong and light officer prices. Start at the direct distance and
    minimize over each possible first home capture. This is the value
    operation performed by Path::get, before the cap on unreachable prices. -/
namespace Chess.Post.Tables
open Ledger Kind Cpp

variable {s t o h : Sq} {m : Move} {k : Kind} {p : Pos} {strong : Bool}

def fee (strong : Bool) (n : Nat) := if strong then n+n else n

def direct (strong : Bool) (k : Kind) (o s : Sq) :=
  fee strong (ride k o s)

def extra (strong : Bool) (k : Kind) (h x : Sq) :=
  if strong then distance k x h
  else if k=bishop ∧ colour x≠colour h then 50 else 0

def visit (strong : Bool) (δ : Sq → Nat) (k : Kind) (o h s : Sq) :=
  direct strong k o h - 1 + extra strong k h s + δ s

def cheapest (f : Sq → Nat) (d : Nat) (xs : List Sq) :=
  xs.foldr (fun h v => min (f h) v) d

theorem cheapest_bound (f : Sq → Nat) (d : Nat) (xs : List Sq) :
    cheapest f d xs ≤ d ∧ ∀ h ∈ xs, cheapest f d xs ≤ f h := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons x xs ih =>
    change min (f x) (cheapest f d xs) ≤ d ∧ _
    refine ⟨Nat.le_trans (Nat.min_le_right _ _) ih.1,?_⟩
    intro h hh
    rcases List.mem_cons.mp hh with rfl|rest
    · exact Nat.min_le_left _ _
    exact Nat.le_trans (Nat.min_le_right _ _) (ih.2 h rest)

theorem bound_cheapest {f : Sq → Nat} {d n : Nat} {xs : List Sq}
    (base : n ≤ d) (via : ∀ h ∈ xs, n ≤ f h) : n ≤ cheapest f d xs := by
  induction xs with
  | nil => exact base
  | cons x xs ih =>
    exact Nat.le_min.mpr ⟨via x List.mem_cons_self,ih fun h hh => via h (List.mem_cons_of_mem _ hh)⟩

theorem bound_shift {f : Sq → Nat} {d n c : Nat} {xs : List Sq}
    (base : n ≤ d+c) (via : ∀ h ∈ xs, n ≤ f h + c) :
    n ≤ cheapest f d xs + c := by
  have step := bound_cheapest (n:=n-c) (f:=f) (d:=d) (xs:=xs) (by omega)
    (fun h hh => by have := via h hh; omega)
  omega

def landings (δ : Sq → Nat) := origins.filter fun h => decide (δ h=0)

def value (strong : Bool) (δ : Sq → Nat) (k : Kind) (o s : Sq) :=
  cheapest (fun h => visit strong δ k o h s) (direct strong k o s) (landings δ)

theorem via_step (step : OfficerStep k t s) (on : h ∈ squares) :
    extra strong k h t ≤ extra strong k h s + strong.toNat := by
  cases strong
  · by_cases b : k=bishop
    · subst k
      have attack := step.2.2.2
      simp only [attacks,Bool.and_eq_true,diag,decide_eq_true_eq] at attack
      have same : colour t=colour s := by unfold colour; omega
      simp [extra,same]
    · simp [extra,b]
  · exact officer_triangle step on

theorem officer_step (δ : Sq → Nat) (step : OfficerStep k t s) (ho : o ∈ squares)
    (high : ∀ x : Sq, 2≤x.2 → δ x=1) :
    value strong δ k o t ≤ value strong δ k o s + δ t + strong.toNat := by
  have src := ride_step step ho
  have dst := cheapest_bound (fun h => visit strong δ k o h t)
    (direct strong k o t) (landings δ)
  rw [Nat.add_assoc]
  apply bound_shift
  · by_cases zero : δ t=0
    · have low : t.2 < 2 := by
        apply Decidable.byContradiction; intro bad
        have := high t (by omega)
        omega
      have mem : t ∈ origins := by
        have file := ((mem_squares _).mp step.1).1
        simp only [origins,List.mem_append,files,List.mem_map,List.mem_range,Prod.ext_iff]
        by_cases r : t.2=0
        · exact .inl ⟨_,file,rfl,r.symm⟩
        exact .inr ⟨_,file,rfl,by omega⟩
      have v : value strong δ k o t ≤ visit strong δ k o t t :=
        dst.2 t (List.mem_filter.mpr ⟨mem,decide_eq_true zero⟩)
      have same := (distance_zero (k:=k) step.1 step.1).mpr rfl
      cases strong <;> simp [direct,fee,visit,extra,same] at v ⊢ <;> omega
    · have b : value strong δ k o t ≤ direct strong k o t := dst.1
      cases strong <;> simp [direct,fee] at b ⊢ <;> omega
  intro h hh
  have v : value strong δ k o t ≤ visit strong δ k o h t := dst.2 h hh
  have on : h ∈ squares := by
    have q := (List.mem_filter.mp hh).1
    simp only [origins,List.mem_append,files,List.mem_map,List.mem_range] at q
    rcases q with ⟨_,u,rfl⟩|⟨_,u,rfl⟩ <;> rw [mem_squares] <;> exact ⟨u,by simp⟩
  have grow := via_step (strong:=strong) step on
  simp only [visit] at v ⊢
  omega

theorem direct_bound (δ : Sq → Nat) (k : Kind) (o s : Sq) :
    value strong δ k o s ≤ direct strong k o s :=
  (cheapest_bound _ _ _).1

theorem castle_step (δ : Sq → Nat) (ok : allowed p k m=true) (side : p.turn=black)
    (castle : isCastle k m=true) (high : ∀ x : Sq, 2≤x.2 → δ x=1) :
    value strong δ k o m.dst ≤ value strong δ k o m.src + δ m.dst + strong.toNat := by
  obtain ⟨rfl,_,toSq,_⟩ := castle_info ok castle
  rw [side] at toSq
  have up : 2≤m.dst.2 := by rw [toSq]; exact (by decide : 2≤7)
  rw [high _ up]
  have d : ride king o m.dst≤1 := by
    rw [toSq]; cases short m <;> simp [ride] <;> decide
  have b := direct_bound (strong:=strong) δ king o m.dst
  cases strong <;> simp [direct,fee] at b ⊢ <;> omega

#print axioms officer_step
end Chess.Post.Tables
