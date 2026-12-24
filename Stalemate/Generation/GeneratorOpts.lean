import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.DropTotal

namespace Chess.Generator
open Kind Ledger PawnPath Keys Reconstruct Endpoint

/-- The inner pawnset loops as a predicate on on-board targets.
    The move limit is the remaining pawn-move allowance. -/
def reachable (f w : Nat) (s : Sq) : Bool :=
  decide (1 ≤ s.2 ∧ s.2 ≤ min 6 (if w=0 then 1 else 2+w) ∧
    f - (s.2-1) ≤ s.1 ∧ s.1 ≤ min 7 (f+s.2-1))

def effort (mode : Option Bool) (a : Sq) (code : Int) : Nat :=
  if 0 ≤ code then trip officerDistance mode (dest code) a (piece a code) else 0

def price (allowF : Bool) (a : Sq) (code : Int) : Nat :=
  if 0 ≤ code then dropAt allowF a code else 0

def loss (code : Int) : Nat := if 0 ≤ code then 0 else 1

def promo (s : Sq) : List Int :=
  [encode (0,1) s rook, encode (0,1) s knight, encode (0,1) s bishop]

/-- Collapse queen promotions into the rook code, as in the archive.
    The destination of a promoted survivor is chosen at the same step. -/
def choices (a : Sq) (w : Nat) : List Int :=
  (if a=(4,0) then [] else [-1]) ++
  (if a.2=1 then
    ((squares.filter (reachable a.1 w)).map fun t => encode a t pawn) ++
      (if 5 ≤ w then squares.flatMap promo else [])
   else squares.map fun t => encode a t (baseKind a.1))

variable {a t : Sq} {z : Kind} {q : Pos} {l : Labels} {w : Nat} {mode : Option Bool}

private theorem option_live (g : Valid 5 q.board l) (ha : a ∈ origins) (ht : t ∈ squares)
    (occ : q.board t=some (white,z)) (org : (l t).origin=a)
    (fits : effort mode a (field q l a) ≤ w) : field q l a ∈ choices a w := by
  have path := g.path _ _ occ
  have eq := encoded g ht occ
  rw [org] at eq
  have fareAt := fare_at (cs:=mode) g ht occ
  rw [org] at fareAt
  have cost : trip officerDistance mode t a z ≤ w := by
    have pos : 0 ≤ field q l a := by rw [eq]; exact Int.ofNat_nonneg _
    rw [←fareAt, fare, endpoint, reading q l ha]
    rwa [effort, if_pos pos] at fits
  apply List.mem_append_right
  rw [eq]
  have base := (white_base path).2
  rw [org] at base
  rcases base with rank|rank
  · rw [if_neg (by arith : a.2≠1)]
    have same := officer_journey path (org ▸ rank)
    have ident := same.2.1
    rw [org] at ident
    exact List.mem_map.mpr ⟨t,ht,by rw [ident]⟩
  · rw [if_pos rank]
    simp only [trip,rank,show ¬ (1:Nat) = 0 by decide,if_false] at cost
    by_cases plain : z=pawn
    · subst z
      simp only [if_true] at cost
      obtain ⟨_,_,lo,hi,dev,_⟩ := journey_pawn_travel path
      rw [org] at dev
      have inside := (mem_squares _).mp ht
      have allowed : reachable a.1 w t = true := by
        unfold reachable
        apply decide_eq_true
        unfold minMoves at cost
        unfold dx at cost dev
        split at cost <;> split <;> arith
      exact List.mem_append_left _ (List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,allowed⟩,rfl⟩)
    · rw [if_neg plain] at cost
      apply List.mem_append_right
      rw [if_pos (show 5 ≤ w by arith)]
      apply List.mem_flatMap.mpr
      refine ⟨t,ht,?_⟩
      cases z <;> simp [promo,encode,rank] at *

theorem option_case (g : Valid 5 q.board l) (h : Terminal q) (ha : a ∈ origins)
    (fits : effort mode a (field q l a) ≤ w) : field q l a ∈ choices a w := by
  by_cases alive : 0 ≤ field q l a
  · obtain ⟨s,inside,k,occ,org,_⟩ := survivor (q:=q) (l:=l) ha (by rw [reading q l ha]; exact alive)
    exact option_live g ha inside occ org fits
  · have notKing : a ≠ (4,0) := by
      intro eq
      have live := (endpoint_origin g (h.bounds white) (h.royals white)).1
      rw [royal_origin g h,←eq,active_iff,reading q l ha] at live
      exact alive live.2
    have lost : field q l a = -1 := by
      unfold field at alive ⊢
      split at alive
      · rfl
      · exact (alive (Int.ofNat_nonneg _)).elim
    unfold choices
    rw [if_neg notKing,lost]
    exact List.mem_append_left _ (List.mem_cons_self)

#print axioms option_case
end Chess.Generator
