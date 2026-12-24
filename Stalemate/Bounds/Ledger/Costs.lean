import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Ledger.History
import Stalemate.Bounds.Ledger.JourneyPawn
import Stalemate.Generation.Endpoint.EndpointMasks

namespace Chess.Ledger
open Kind Endpoint PawnPath
abbrev Table := Kind → Sq → Sq → Nat

def Agreement (l r : Labels) : Prop :=
  ∀ s, (l s).origin = (r s).origin ∧ (l s).paid = (r s).paid

theorem Agreement.write {l r : Labels} (h : Agreement l r) (s t : Sq) (cost a b : Nat) :
    Agreement (Ledger.write l s t cost a) (Ledger.write r s t cost b) := by
  intro x
  by_cases e : x=t
  · subst x; simp [Ledger.write,Label.add,(h s).1,(h s).2]
  · simpa [Ledger.write,e] using h x

theorem Agreement.record {l r : Labels} (h : Agreement l r) (p : Pos) (k : Kind)
    (m : Move) (a b : Nat) : Agreement (Ledger.record a p l k m) (Ledger.record b p r k m) := by
  have w := h.write m.src m.dst 1 (fee a p k m) (fee b p k m)
  unfold Ledger.record
  dsimp only
  split
  · exact w.write _ _ _ _ _
  · exact w

theorem Trace.agree {p q : Pos} {l r x : Labels} {a b : Nat} {ms : List Move}
    (tr : Trace a p l ms q x) (same : Agreement l r) :
    ∃ y, Trace b p r ms q y ∧ Agreement x y := by
  induction tr generalizing r with
  | nil => exact ⟨_,.nil,same⟩
  | @cons p _ _ _ m _ k ok _ ih =>
    obtain ⟨y,run,eq⟩ := ih (same.record p k m a b)
    exact ⟨y,.cons ok run,eq⟩

theorem Shared.transfer {p : Pos} {l r : Labels} {cs : Option Bool}
    (s : Shared cs p l) (e : Agreement l r) : Shared cs p r := by
  intro a z occ rank
  rw [←(e a).1] at rank
  unfold Tracked
  rw [←(e a).1,←(e a).2]
  exact s a z occ rank

def trip (d : Table) (cs : Option Bool) (s o : Sq) (z : Kind) : Nat :=
  if o.2=0 then refCost cs o + d z (refSquare cs o) s
  else if z=pawn then minMoves o.1 s.1 s.2
  else 5 + (if s.2 < 7 then 1 else 0)

def sacrifices (s o : Sq) (z : Kind) : Nat :=
  if z=pawn then minOffers o.1 s.1 s.2 else 0

def resting (cs : Option Bool) (s o : Sq) (z : Kind) : Prop :=
  (o.2=0 ∧ s=refSquare cs o) ∨ (o.2=1 ∧ z=pawn ∧ s=o)

variable {q : Pos} {l : Labels} {roof : Nat} {cs : Option Bool} {d : Table}
  {s : Sq} {z : Kind}

theorem white_base {a : Label} (h : Journey roof s (white,z) a) :
    a.origin.1 < 8 ∧ (a.origin.2=0 ∨ a.origin.2=1) := by
  obtain ⟨k,home⟩ := origin_exists h
  generalize a.origin = u at *
  obtain ⟨f,r⟩ := u
  by_cases e : f ≥ 8
  · simp [start,e] at home
  · refine ⟨by simp; arith,?_⟩
    simp only [start,e,if_false] at home
    split at home <;> simp_all [white,black]

theorem labor_cost (g : Valid roof q.board l) (sh : Shared cs q l) (ad : Admissible d)
    (occ : q.board s=some (white,z)) :
    trip d cs s (l s).origin z ≤ (l s).paid := by
  have h := g.path _ _ occ
  unfold trip
  split
  · next rank => exact sh.price ad occ rank
  · next ne =>
    have rank := (white_base h).2.resolve_left ne
    split
    · next eq => subst z; exact (journey_pawn_travel h).2.2.2.2.2
    · next np => exact journey_promotion h rank np

theorem active_cost (g : Valid roof q.board l) (sh : Shared cs q l)
    (occ : q.board s=some (white,z)) (away : ¬resting cs s (l s).origin z) :
    1 ≤ (l s).paid := by
  have h := g.path _ _ occ
  rcases (white_base h).2 with base|pawnBase
  · obtain ⟨n,w,e⟩ := sh _ _ occ base
    cases n with
    | succ => arith
    | zero =>
      have eq : s = refSquare cs (l s).origin := by
        generalize refSquare cs (l s).origin = t at *
        cases w; rfl
      exact (away (.inl ⟨base,eq⟩)).elim
  · by_cases un : z=pawn
    · subst z
      obtain ⟨_,_,lo,_,dev,cost⟩ := journey_pawn_travel h
      by_cases low : s.2=1
      · have eq : s=(l s).origin := by
          apply Prod.ext <;> unfold dx at dev <;> arith
        exact (away (.inr ⟨pawnBase,rfl,eq⟩)).elim
      · unfold minMoves at cost; split at cost <;> arith
    · have h' := journey_promotion h pawnBase un; arith

theorem gift_cost (g : Valid roof q.board l) (hi : roof ≤ 5)
    (occ : q.board s=some (white,z))
    (paid : z=pawn → (l s).origin.1 ≠ s.1 → min 5 s.2 ≤ roof) :
    sacrifices s (l s).origin z ≤ (l s).gifts := by
  by_cases e : z=pawn
  · subst z
    simp only [sacrifices,if_true]
    by_cases eq : (l s).origin.1=s.1
    · simp [minOffers,dx,eq]
    · exact (journey_pawn_bounds (g.path _ _ occ) (paid rfl eq) hi).2.2
  · simp [sacrifices,e]

end Chess.Ledger
