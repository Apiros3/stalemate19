import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.CandidateCoverage

/-!
The independent generator can also be projected to the exact branches of
pawnset. Sentinel -2 means that this origin occupies the single pending
promotion slot. Its destination and type are not yet chosen.
-/
namespace Chess.Generator.Pawnset
open Kind Ledger PawnPath Keys Reconstruct Endpoint

def compress (c : Int) := if 64 ≤ c then -2 else c

def choices (a : Sq) (remaining : Nat) (prom : Bool) : List Int :=
  [-1] ++ (if !prom && decide (5 ≤ remaining) then [-2] else []) ++
    ((squares.filter (reachable a.1 remaining)).map fun t => encode a t pawn)

def pcost (a : Sq) (c : Int) : Nat := if c = -2 then 5 else pawnPart a c
def lost (c : Int) : Nat := if c = -2 then 0 else loss c

theorem cost_eq (a : Sq) (x : Int) (row : a.2=1) (ok : -1 ≤ x) :
    pcost a (compress x) = pawnPart a x ∧ lost (compress x) = loss x ∧
    (∀ allowF, price allowF a (compress x) = price allowF a x) ∧
    (compress x = -2 → 5 ≤ pawnPart a x) := by
  by_cases high : 64 ≤ x
  · simp [compress,high,lost,loss,pcost,pawnPart,price,dropAt,row,
      show 0 ≤ x by arith,show ¬ x<64 by arith]
  · simp [compress,high,lost,pcost,show x ≠ -2 by arith]

theorem slot_properties {a : Sq} {q : Pos} {l : Labels} {pc : Nat} {prom : Bool}
    (ha : a ∈ pawns) (g : Valid 5 q.board l)
    (fits : pawnPart a (field q l a) ≤ pc) (one : prom=true → pc < 5) :
    compress (field q l a) ∈ choices a pc prom ∧
    -1 ≤ field q l a := by
  have row : a.2=1 := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    rfl
  have origin : a ∈ origins := List.mem_append_right _ ha
  by_cases live : 0 ≤ field q l a
  · refine ⟨?_,by arith⟩
    by_cases high : 64 ≤ field q l a
    · have enough : 5 ≤ pc := by
        rw [pawnPart,if_pos ⟨row,live⟩,if_neg (by arith : ¬field q l a < 64)] at fits
        exact fits
      have none : prom=false := by cases prom <;> simp_all <;> arith
      simp [compress,high,choices,none,enough]
    have active : a ∈ Keys.active (signature q l) :=
      active_iff.mpr ⟨origin,by rw [reading q l origin]; exact live⟩
    let t := endpoint (signature q l) a
    have own : q.board t=some (white,pawn) := ordinary_pawn g active (decide_eq_true
      ⟨row,by rw [reading q l origin]; arith⟩)
    have hs : t ∈ squares := (located active).1
    have eq : (l t).origin=a := (located active).2.1
    obtain ⟨_,_,lo,hi,dev,_⟩ := journey_pawn_travel (g.path _ _ own)
    rw [eq] at dev
    have fair : minMoves a.1 t.1 t.2 ≤ pc := by
      unfold t endpoint
      rw [reading q l origin]
      rwa [pawnPart,if_pos ⟨row,live⟩,if_pos (by arith : field q l a < 64)] at fits
    have reach : reachable a.1 pc t=true := by
      have inside := (mem_squares _).mp hs
      unfold reachable
      apply decide_eq_true
      unfold minMoves at fair
      unfold dx at fair dev
      split at fair <;> split <;> arith
    have id := encoded g hs own
    rw [eq] at id
    exact List.mem_append_right _ (List.mem_map.mpr
      ⟨t,List.mem_filter.mpr ⟨hs,reach⟩,by rw [compress,if_neg high,id]⟩)
  · have absent : field q l a = -1 := by
      unfold field at live ⊢
      split at live
      · rfl
      · exact (live (Int.ofNat_nonneg _)).elim
    simp [absent,compress,choices]

/-- Aggregate charge of a branch equals C++ drops plus nearby. -/
def splits (allowF : Bool) (a : Sq) (c : Int) : Int × Int :=
  let t := dest c
  let d := if 0 ≤ c then minOffers a.1 t.1 t.2 else 0
  (d,(price allowF a c : Int)-d)

theorem total_split (allowF : Bool) (a : Sq) (c : Int) :
    (splits allowF a c).1 + (splits allowF a c).2 = (price allowF a c : Int) := by
  simp only [splits]; arith

#print axioms slot_properties
end Chess.Generator.Pawnset
