import Stalemate.Search.Reference.SearchPrices
import Stalemate.Bounds.Groups.GroupDistance

/-! Death-square pricing. Reach tables can be supplied by a transparent
    breadth-first search or as certificates. The two properties demanded
    below are checked at the source and at each admissible ordinary edge.
    Pawns in survive.h deliberately use the empty-board table. -/
namespace Chess.Cpp.Deaths
open Ledger Kind Groups

structure Table where
  mode : Option Bool
  obstacle : Sq → Sq → Bool
  path : Sq → Sq → Nat

def Table.reach (d : Table) (a s : Sq) :=
  if a.2=1 then distance pawn a s else d.path a s

def Unblocked (d : Table) (a s t : Sq) : Prop :=
  d.obstacle a t=false ∧
    ∀ u ∈ squares, between s t u=true → d.obstacle a u=false

structure Geometry (d : Table) : Prop where
  home : ∀ a ∈ origins, d.path a (refSquare d.mode a)=0
  edge : ∀ a ∈ origins, a.2=0 → ∀ s t, OfficerStep (baseKind a.1) s t →
    Unblocked d a s t → d.path a s < 9 → d.path a t ≤ d.path a s + 1

/-- The castle pair is uncharged until relocated. An officer walks from
    its reference square, a pawn may have just promoted, and only the next
    move after that can use the blanket six-move allowance of deaths.h. -/
def Route (d : Table) (pending : Option Bool) (s : Sq) (z : Kind) (b : Label) : Prop :=
  involved pending b.origin=false →
    (b.origin.2=1 →
       (distance pawn b.origin s ≤ b.paid ∨ 6 ≤ b.paid) ∧ (z≠pawn → 5 ≤ b.paid)) ∧
    (b.origin.2=0 → b.paid≤9 →
      refCost d.mode b.origin + d.path b.origin s ≤ b.paid)

def Tracks (d : Table) (pending : Option Bool) (p : Pos) (l : Labels) :=
  ∀ s z, p.board s=some (white,z) → Route d pending s z (l s)

def Blocked (d : Table) (pending : Option Bool) (p : Pos) (l : Labels) :=
  ∀ s z, p.board s=some (white,z) → involved pending (l s).origin=false →
    ∀ u ∈ squares, d.obstacle (l s).origin u=true →
    ∃ y, p.board u=some (white,y) ∧ (l u).origin≠(l s).origin

variable {d : Table} {p q : Pos} {k z : Kind} {l out : Labels} {m : Move}
  {s a : Sq} {pending rem : Option Bool}

theorem birth_row {a : Sq} (ha : a ∈ origins) :
    a ∈ squares ∧ (a.2=0 ∨ a.2=1) := by
  have checked : (origins.all fun i => decide (i∈squares ∧ (i.2=0 ∨ i.2=1)))=true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked a ha)

theorem start_tracks (geom : Geometry d) (g : Valid 5 p.board birth)
    (initial : p.board=start.board) : Tracks d d.mode p birth := by
  intro s z old no
  have hs : s ∈ origins := in_origins g old
  have inboard := (birth_row hs).1
  have home := geom.home s hs
  change involved d.mode s=false at no
  have start : refSquare d.mode s=s ∧ refCost d.mode s=0 := by
    cases e : d.mode with
    | none => exact ⟨rfl,rfl⟩
    | some sh =>
      rw [e] at no
      simp [involved] at no
      simp [refSquare,refCost,no.1,no.2]
  rw [start.1] at home
  constructor
  · intro row
    change s.2=1 at row
    have typ : z=pawn := by
      rw [initial] at old
      obtain ⟨x,y⟩ := s
      change y=1 at row
      subst y
      have hx : x<8 := ((mem_squares _).mp inboard).1
      simpa [Chess.start,hx,show ¬ x≥8 by arith] using old.symm
    simp [typ,birth,(distance_zero (k:=pawn) inboard inboard).mpr rfl]
  · simp [birth,start.2,home]

theorem no_blockers (ok : allowed p k m=true) (side : p.turn=white)
    (normal : isCastle k m≠true) (np : k≠pawn)
    (shield : Blocked d pending p l) (no : involved pending (l m.src).origin=false) :
    Unblocked d (l m.src).origin m.src m.dst := by
  have own := (moveData ok).2.2.1
  have dest := (moveData ok).2.1
  rw [side] at own
  simp only [allowed,Bool.and_eq_true] at ok
  constructor
  · apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨_,occ,_⟩ := shield _ _ own no _ dest hit
    have land := ok.1.1.1.2
    simp [canLand,side,occ] at land
  · intro u hu midu
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨_,occ,_⟩ := shield _ _ own no _ hu hit
    have ps := ok.1.2
    simp only [pseudo,if_neg np,if_neg normal,attacks,Bool.and_eq_true] at ps
    have cl : clear p.board m.src m.dst=true := by
      cases k with
      | pawn => contradiction
      | rook | bishop | queen => exact ((Bool.and_eq_true ..).mp ps.2).2
      | knight | king =>
        simp only [one,two,near,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps
        simp only [between,mid,decide_eq_true_eq] at midu
        arith
    rw [(clear_iff ..).mp cl _ hu midu] at occ
    contradiction

set_option maxHeartbeats 0 in
theorem pawn_price (ok : allowed p pawn m=true) (side : p.turn=white)
    (a : Sq) (home : a.2=1) (hs : 1 ≤ m.src.2) :
    distance pawn a m.dst ≤ distance pawn a m.src + 1 := by
  have high := ((mem_squares _).mp (moveData ok).2.1).2
  simp only [allowed,Bool.and_eq_true] at ok
  have ps := ok.1.2
  simp only [pseudo,if_true,pawnOK,side,nextRank,Chess.home,front,white,one,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps
  simp only [distance,pawnTravel,deltaCoord,home]
  split at ps <;> simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps <;>
    repeat first | split | arith

theorem ordinary (geom : Geometry d) (g : Valid 5 p.board l)
    (ok : allowed p k m=true) (side : p.turn=white) (normal : isCastle k m≠true)
    (shield : Blocked d pending p l) (tracks : Tracks d pending p l) :
    Route d pending m.dst (bornKind p k m) ((l m.src).add 1 (fee 5 p k m)) := by
  intro no
  have own := (moveData ok).2.2.1
  rw [side] at own
  have past := tracks _ _ own no
  simp only [Label.add]
  constructor
  · intro row
    obtain ⟨old,promoted⟩ := past.1 row
    by_cases pawnNow : k=pawn
    · subst k
      have low := (journey_pawn_travel (g.path _ _ own)).2.2.1
      have step := pawn_price ok side _ row low
      have reach : distance pawn (l m.src).origin m.dst ≤ (l m.src).paid + 1 ∨
          6 ≤ (l m.src).paid + 1 := by arith
      refine ⟨reach,?_⟩
      intro np
      have rank : m.dst.2=7 := by
        by_cases r : m.dst.2=7
        · exact r
        · simp [bornKind,promotes,side,white,back,r] at np
      simp only [distance,pawnTravel,row,rank] at reach
      repeat first | split at reach | arith
    · have enough := promoted pawnNow
      exact ⟨.inr (by arith),fun _ => by arith⟩
  · intro row nine
    have path := past.2 row (by arith)
    obtain ⟨_,typ,np,_⟩ := officer_journey (g.path _ _ own) row
    have step := ordinary_step ok side np normal
    rw [typ] at step
    have travel := geom.edge _ (in_origins g own) row _ _ step
      (no_blockers ok side normal np shield no) (by arith)
    arith

end Chess.Cpp.Deaths
