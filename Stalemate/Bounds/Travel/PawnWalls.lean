import Stalemate.Bounds.Travel.BlackMoves

/-! A white pawn occupying its home rank in the terminal board was
    present on that square before every move. The finite edge checker
    may therefore omit arrivals, departures and slider paths touching it.
-/
namespace Chess.Routes
open Kind Ledger

def Held (walls : Sq → Bool) (p : Pos) : Prop :=
  ∀ s ∈ squares, walls s=true → s.2=1 ∧ p.board s=some (white,pawn)

def bypass (walls : Sq → Bool) : Permit := fun k s t =>
  !walls s && !walls t && (if k=rook ∨ k=bishop ∨ k=queen then
    squares.all fun b => !walls b || !between s t b
    else true)

variable {walls : Sq → Bool} {p : Pos} {k : Kind} {m : Move} {l : Labels} {s : Sq}

theorem heldBack (ok : allowed p k m=true) (g : Valid 5 p.board l)
    (heldAfter : Held walls (after p k m)) : Held walls p := by
  intro a ha mark
  obtain ⟨rank,occ⟩ := heldAfter a ha mark
  refine ⟨rank,?_⟩
  rcases new_piece occ with previous|⟨turn,landing,kind⟩|⟨_,_,wrong⟩
  · exact previous
  · subst a
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
    have prom := ok.1.1.2
    split at kind
    · next yes => simp [yes,←kind] at prom
    · subst k
      have src := ok.1.1.1.1.2
      rw [←turn] at src
      have lo := (journey_pawn_travel (g.path _ _ src)).2.2.1
      have move := ok.1.2
      simp only [pseudo,if_true,pawnOK,←turn,white,nextRank,front] at move
      split at move <;> simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at move <;> omega
  · contradiction

theorem heldTrace {q : Pos} {out : Labels} {ms : List Move}
    (hist : Trace 5 p l ms q out) (g : Valid 5 p.board l) (endH : Held walls q) :
    Held walls p := by
  induction hist with
  | nil => exact endH
  | cons ok _ ih => exact heldBack ok g (ih (valid_step g ok) endH)

theorem bypassed (ok : allowed p k m=true) (turn : p.turn=black) (g : Valid 5 p.board l)
    (heldAfter : Held walls (after p k m)) : bypass walls k m.src m.dst=true := by
  have before := heldBack ok g heldAfter
  simp only [allowed,Bool.and_eq_true,inside,decide_eq_true_eq] at ok
  have start := ok.1.1.1.1.2
  rw [turn] at start
  have hs := (mem_squares m.src).mpr ok.1.1.1.1.1.1
  have ht := (mem_squares m.dst).mpr ok.1.1.1.1.1.2
  have leave : walls m.src≠true := by
    intro h; rw [(before _ hs h).2] at start; simp [white,black] at start
  have enter : walls m.dst≠true := by
    intro h
    have blocked := (heldAfter _ ht h).2
    by_cases cs : isCastle k m=true <;> by_cases ep : takeEP p k m=true <;>
      simp [after,cs,ep,turn,shift,black,white] at blocked
    all_goals repeat first | split at blocked | contradiction | simp at blocked
  simp only [bypass,Bool.eq_false_iff.mpr leave,Bool.eq_false_iff.mpr enter,
    Bool.not_false,Bool.true_and]
  split
  · next shape =>
    have clearLine : clear p.board m.src m.dst=true := by
      have pseudoOK := ok.1.2
      rcases shape with rfl|rfl|rfl <;>
        simp [pseudo,isCastle,attacks] at pseudoOK <;> exact pseudoOK.2.2
    apply List.all_eq_true.mpr
    intro b hb
    by_cases marked : walls b=true
    · have occupancy := (before _ hb marked).2
      have avoids : between m.src m.dst b ≠ true := by
        intro ray; rw [(clear_iff ..).mp clearLine b hb ray] at occupancy; contradiction
      simp [avoids]
    · simp [marked]
  · rfl

#print axioms heldTrace
#print axioms bypassed
end Chess.Routes
