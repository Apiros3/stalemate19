import Stalemate.Generation.GenBudget

/-!
Finite survivor search. Executable relaxation of the candidate generator.
Pawn identities are assigned before officers. The remaining counters are
the combined travel budget, the exact pawnset partition (base promotion
charge five), the opposing offering budget and the permitted losses.
-/
namespace Chess.Generator
open Kind Ledger PawnPath Keys Reconstruct Endpoint

def put (used : List Sq) (c : Int) := if 0≤c then dest c :: used else used

def go (mode : Option Bool) (allowF : Bool) :
    List Sq → Nat → Nat → Nat → Nat → List Sq → List (List Int)
  | [], _, pc, _, _, _ => if pc=0 then [[]] else []
  | a :: ids,w,pc,b,h,used =>
    (choices a w).flatMap fun c =>
      let cost := effort mode a c
      let charge := price allowF a c
      let part := pawnPart a c
      if cost ≤ w ∧ part ≤ pc ∧ charge ≤ b ∧ loss c ≤ h ∧ (0≤c → dest c ∉ used) then
        (go mode allowF ids (w-cost) (pc-part) (b-charge) (h-loss c) (put used c)).map (c :: ·)
      else []

def sitting (f : Sq → Int) (ids : List Sq) :=
  (ids.filter fun a => decide (0 ≤ f a)).map fun a => dest (f a)

theorem sitting_once (q : Pos) (l : Labels) : (sitting (field q l) order).Nodup := by
  have same : sitting (field q l) origins = survivors (signature q l) := by
    have mask : origins.filter (fun a => decide (0 ≤ field q l a)) = active (signature q l) := by
      unfold active
      apply List.filter_congr
      intro a ha; rw [reading q l ha]
    rw [sitting,mask]
    apply List.map_congr_left
    intro a ha
    rw [endpoint,reading q l (active_iff.mp ha).1]
  have once : (sitting (field q l) origins).Nodup := by rw [same]; apply survivors_nodup
  exact ((order_perm.symm.filter _).map _).nodup once

variable {q : Pos} {l : Labels} {mode : Option Bool} {allowF : Bool}

/-- The actual target survives each recursive test, not just the final
    accounting comparison. -/
theorem go_complete (g : Valid 5 q.board l) (term : Terminal q)
    {ids : List Sq} {w pc b h : Nat} {used : List Sq}
    (sub : ids ⊆ origins)
    (moves : account (field q l) (effort mode) ids ≤ w)
    (partition : account (field q l) pawnPart ids = pc)
    (payments : account (field q l) (price allowF) ids ≤ b)
    (losses : account (field q l) (fun _ => loss) ids ≤ h)
    (unique : (sitting (field q l) ids).Nodup)
    (free : ∀ s ∈ sitting (field q l) ids, s ∉ used) :
    ids.map (field q l) ∈ go mode allowF ids w pc b h used := by
  induction ids generalizing w pc b h used with
  | nil =>
    have zero : pc=0 := partition.symm
    simp [go,zero]
  | cons a ids ih =>
    have ha : a ∈ origins := sub (by simp)
    have less : ids ⊆ origins := fun _ t => sub (List.mem_cons_of_mem a t)
    have cost := moves
    simp only [account,List.map_cons,List.sum_cons] at cost partition payments losses
    have fits : effort mode a (field q l a) ≤ w := by omega
    have offered := option_case g term ha fits
    have info :
        (0 ≤ field q l a → dest (field q l a) ∉ used) ∧
        (sitting (field q l) ids).Nodup ∧
        ∀ s ∈ sitting (field q l) ids, s ∉ put used (field q l a) := by
      by_cases present : 0 ≤ field q l a
      · have eq : sitting (field q l) (a::ids) = dest (field q l a) :: sitting (field q l) ids := by
          simp [sitting,present]
        rw [eq] at unique free
        obtain ⟨absent,nd⟩ := List.nodup_cons.mp unique
        refine ⟨fun _ => free _ List.mem_cons_self,nd,?_⟩
        intro s hs
        have ne : s ≠ dest (field q l a) := by rintro rfl; contradiction
        simp [put,present,ne,free _ (List.mem_cons_of_mem _ hs)]
      · have eq : sitting (field q l) (a::ids) = sitting (field q l) ids := by
          simp [sitting,present]
        rw [eq] at unique free
        exact ⟨fun p => (present p).elim,unique,by simpa [put,present] using free⟩
    rw [go,List.map_cons]
    apply List.mem_flatMap.mpr
    refine ⟨_,offered,?_⟩
    dsimp only
    rw [if_pos (And.intro fits (And.intro (by omega)
      (And.intro (by omega) (And.intro (by omega) info.1))))]
    exact List.mem_map.mpr ⟨_,ih less (by simp only [account]; omega) (by simp only [account]; omega)
      (by simp only [account]; omega) (by simp only [account]; omega) info.2.1 info.2.2,rfl⟩

#print axioms go_complete
end Chess.Generator
