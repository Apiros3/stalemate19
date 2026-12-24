import Stalemate.Constructive.Lists
import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Ledger.Tally

/-! Initial node of the short search. The board supplies a common king
    square, every surviving identity on its reference square, and a list
    of the other identities, including all captured pieces. -/
namespace Chess.Ledger
open Endpoint Kind
noncomputable section

variable {roof : Nat} {q : Pos} {l : Labels} {cs : Option Bool} {s : Sq} {z : Kind}

private theorem original_king {u : Man} {a : Label} (h : Journey roof s u a)
    (hk : u=(white,king)) : start.board a.origin = some (white,king) := by
  induction h with
  | initial home => exact hk ▸ home
  | @moved p k m l prev ok ih =>
    simp only [Prod.mk.injEq] at hk
    have no : promotes p.turn k m.dst ≠ true := by
      intro yes
      simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
      have prom := ok.1.1.2
      simp [yes] at prom hk
      exact prom.2 hk.2
    exact ih (Prod.ext hk.1 (by simpa only [if_neg no] using hk.2))
  | joint => simp at hk

theorem king_identity (g : Valid roof q.board l) (occ : q.board s=some (white,king)) :
    (l s).origin=(4,0) := by
  have path := g.path _ _ occ
  have h := original_king path rfl
  obtain ⟨hx,hr⟩ := white_base path
  generalize (l s).origin = o at *
  obtain ⟨f,r⟩ := o
  simp only at hx hr
  rcases hr with rfl|rfl
  · simp [start,show ¬f ≥ 8 by arith,baseKind] at h
    repeat first | split at h | contradiction | simp_all | arith
  · simp [start,show ¬f ≥ 8 by arith] at h

theorem royal_origin (g : Valid roof q.board l) (h : Terminal q) :
    (l (q.royal white)).origin=(4,0) := king_identity g (h.royals white)

theorem royal_exclusive (g : Valid roof q.board l) (h : Terminal q)
    (occ : q.board s=some (white,z)) : (l s).origin=(4,0) ↔ s=q.royal white := by
  constructor
  · intro eq
    exact g.distinct _ _ _ _ occ (h.royals white) (eq.trans (royal_origin g h).symm)
  · intro eq; rw [eq,royal_origin g h]

def origins : List Sq :=
  (files.map fun x => (x,0)) ++ (files.map fun x => (x,1))

theorem origins_once : origins.Nodup := by decide +kernel
theorem origins_length : origins.length=16 := by decide +kernel

theorem in_origins (g : Valid roof q.board l) (occ : q.board s=some (white,z)) :
    (l s).origin ∈ origins := by
  obtain ⟨hx,hr⟩ := white_base (g.path _ _ occ)
  rcases hr with r|r
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_range.mpr hx,Prod.ext rfl r.symm⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_range.mpr hx,Prod.ext rfl r.symm⟩)

theorem other_origins (g : Valid roof q.board l) (h : Terminal q)
    (occ : q.board s=some (white,z)) (other : s ≠ q.royal white) :
    (l s).origin ∈ origins.erase (4,0) :=
  origins_once.finite_mem_erase_iff.mpr ⟨fun eq => other ((royal_exclusive g h occ).mp eq),in_origins g occ⟩

theorem other_length : (origins.erase (4,0)).length=15 := by decide +kernel

instance decResting (cs : Option Bool) (s o : Sq) (z : Kind) :
    Decidable (resting cs s o z) := by unfold resting; infer_instance


def seed (q : Pos) (l : Labels) (cs : Option Bool) : Placement q where
  occ := fun s => s ∈ squares ∧ ∃ z, q.board s=some (white,z) ∧
    (s=q.royal white ∨ resting cs s (l s).origin z)
  shown := fun s z => s ∈ squares ∧ q.board s=some (white,z) ∧
    (s=q.royal white ∨ resting cs s (l s).origin z)
  partialOcc := by rintro s ⟨_,z,h,_⟩; exact ⟨z,h⟩
  located := by rintro s z ⟨hs,h,o⟩; exact ⟨hs,⟨hs,z,h,o⟩,h⟩

  occDec := fun _ => by infer_instance
  shownDec := fun _ _ => by infer_instance


theorem seed_king (h : Terminal q) : (seed q l cs).occ (q.royal white) :=
  ⟨h.bounds white,king,h.royals white,Or.inl rfl⟩

theorem seed_compatible : Compatible (seed q l cs) l cs :=
  fun _ hs z occ r => ⟨hs,z,occ,.inr r⟩

theorem seed_cheap (h : Terminal q) : Cheap (seed q l cs) roof l := by
  rintro t ht ⟨_,z,here,placed⟩ occ shifted
  rw [occ] at here
  have kind := (Prod.mk.inj (Option.some.inj here)).2
  subst z
  rcases placed with eq|⟨row,e⟩|⟨_,_,e⟩
  · rw [eq,h.royals] at occ; contradiction
  · have rank := h.pawns t ht occ
    have r : (refSquare cs (l t).origin).2=0 := by
      cases cs with
      | none => exact row
      | some sh =>
        simp only [refSquare]; split
        · rfl
        · split
          · rfl
          · exact row
    have bad := (congrArg Prod.snd e).trans r
    arith
  · exact (shifted (congrArg Prod.fst e.symm)).elim

def placedOrigins (m : Placement q) (l : Labels) :=
  (squares.filter fun s => decide (m.occ s)).map fun s => (l s).origin

theorem placed_mem {m : Placement q} {a : Sq} :
    a ∈ placedOrigins m l ↔ ∃ s ∈ squares, m.occ s ∧ (l s).origin=a := by
  simp [placedOrigins,and_assoc]

theorem placed_nodup (g : Valid roof q.board l) (m : Placement q) :
    (placedOrigins m l).Nodup := by
  unfold placedOrigins List.Nodup
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter _ squares_once)
  intro s t h k ne tie
  obtain ⟨i,hs⟩ := m.partialOcc _ (of_decide_eq_true (List.mem_filter.mp h).2)
  obtain ⟨j,ht⟩ := m.partialOcc _ (of_decide_eq_true (List.mem_filter.mp k).2)
  exact ne (g.distinct _ _ _ _ hs ht tie)

theorem placed_length (l : Labels) (m : Placement q) :
    ((placedOrigins m l).length : Int) = count m.occ := by
  unfold placedOrigins count total
  rw [List.length_map]
  generalize squares = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : m.occ x <;> simp [h,flag,ih] <;> arith

def seedActive (q : Pos) (l : Labels) (cs : Option Bool) : List Sq :=
  origins.filter fun a => decide (a ∉ placedOrigins (seed q l cs) l)

theorem seed_active_nodup : (seedActive q l cs).Nodup :=
  List.Pairwise.filter _ origins_once

theorem seed_active_mem {a : Sq} :
    a ∈ seedActive q l cs ↔ a ∈ origins ∧ a ∉ placedOrigins (seed q l cs) l :=
  by simp [seedActive]

theorem seed_active_nonking (g : Valid roof q.board l) (h : Terminal q) :
    (4,0) ∉ seedActive q l cs := by
  intro mem
  exact (seed_active_mem.mp mem).2 (placed_mem.mpr
    ⟨q.royal white,h.bounds white,seed_king h,royal_origin g h⟩)

theorem seed_covers (g : Valid roof q.board l) :
    ∀ s ∈ squares, unseen (seed q l cs) s → (l s).origin ∈ seedActive q l cs := by
  rintro s _ ⟨⟨z,occ⟩,empty⟩
  refine seed_active_mem.mpr ⟨in_origins g occ,?_⟩
  intro mem
  obtain ⟨t,_,placed,eq⟩ := placed_mem.mp mem
  obtain ⟨y,occupied⟩ := (seed q l cs).partialOcc _ placed
  exact empty ((g.distinct _ _ _ _ occupied occ eq) ▸ placed)

private theorem length_eq {xs ys : List Sq} (dx : xs.Nodup) (dy : ys.Nodup)
    (cover : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.length=ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact (by simpa using (cover y).mpr (by simp) : False).elim
  | cons x xs ih =>
    obtain ⟨outside,tail⟩ := List.nodup_cons.mp dx
    have mem := (cover x).mp (by simp)
    have aux : ∀ y, y ∈ xs ↔ y ∈ ys.erase x := by
      intro y
      rw [dy.finite_mem_erase_iff,←cover,List.mem_cons]
      by_cases eq : y=x
      · simp [eq,outside]
      · simp [eq]
    have small := ih tail (dy.erase x) aux
    rw [List.finite_length_erase_of_mem mem] at small
    have pos := List.length_pos_of_mem mem
    rw [List.length_cons]
    arith

theorem seed_partition (g : Valid roof q.board l) :
    let picked := placedOrigins (seed q l cs) l
    let rest := seedActive q l cs
    (picked ++ rest).Nodup ∧ ∀ a, a ∈ picked ++ rest ↔ a ∈ origins := by
  intro picked rest
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨placed_nodup g _,seed_active_nodup,?_⟩
    intro a ha b hb eq
    subst b
    exact (seed_active_mem.mp hb).2 ha
  · intro a
    rw [List.mem_append]
    constructor
    · rintro (ha|ha)
      · obtain ⟨s,_,occ,eq⟩ := placed_mem.mp ha
        obtain ⟨z,here⟩ := (seed q l cs).partialOcc _ occ
        exact eq ▸ in_origins g here
      · exact (seed_active_mem.mp ha).1
    · intro ha
      by_cases mem : a ∈ picked
      · exact .inl mem
      · exact .inr (seed_active_mem.mpr ⟨ha,mem⟩)

theorem seed_count (g : Valid roof q.board l) :
    count (seed q l cs).occ + ((seedActive q l cs).length : Int) = 16 := by
  obtain ⟨nd,cover⟩ := seed_partition (cs:=cs) g
  have card := length_eq nd origins_once cover
  rw [List.length_append,origins_length] at card
  rw [←placed_length l]
  arith

#print axioms royal_origin
#print axioms seed_count
#print axioms seed_covers
end
end Chess.Ledger
