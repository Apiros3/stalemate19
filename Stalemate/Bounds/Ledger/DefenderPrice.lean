import Stalemate.Bounds.Ledger.OfficerDistance
import Stalemate.Bounds.Ledger.Tally

/-! Lower bounds for the move costs of surviving defenders in mob/cover.h.
    Coordinates for priceFromHome are measured from the owner's side.
    Mirroring then yields the Black table in White's coordinates. -/
namespace Chess.Ledger
open Kind PawnPath

def priceFromHome (s : Sq) (z : Kind) : Nat :=
  let d := fun f => officerDistance z (f,0) s
  match z with
  | pawn => if 1 ≤ s.2 ∧ s.2 ≤ 6 then s.2 - 1 - (if s.2 ≥ 3 then 1 else 0) else 9
  | knight => min 5 (min (d 1) (d 6))
  | bishop => min 5 (min (d 2) (d 5))
  | queen => min 5 (d 3)
  | rook => min 5 (min (min (d 0) (d 7)) (min (d 3) (d 5)))
  | king => min 9 (min (d 4) (min (1+d 2) (1+d 6)))

def defenderPrice (s : Sq) (z : Kind) : Nat := priceFromHome (mirrorSq s) z

theorem base_price {s a : Sq} {z : Kind} {cs : Option Bool}
    (inside : a.1<8) (rank : a.2=0) (kind : z=baseKind a.1) :
    priceFromHome s z ≤ refCost cs a + officerDistance z (refSquare cs a) s := by
  obtain ⟨x,r⟩ := a
  change r=0 at rank
  change x<8 at inside
  subst r z
  have files : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 := by omega
  rcases files with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases cs with _|(_|_) <;>
    simp [baseKind,priceFromHome,refCost,refSquare,corner,transit,back,white] <;> omega

theorem king_origin {roof : Nat} {s : Sq} {u : Man} {l : Label}
    (h : Journey roof s u l) : u=(white,king) → l.origin.2=0 := by
  induction h with
  | @initial s u home =>
    intro code
    subst u
    exact (white_base (.initial (roof:=0) home)).2.resolve_right (by
      intro eq
      change s.2=1 at eq
      simp [start,eq] at home)
  | @moved p k m l prev ok ih =>
    intro code
    split at code
    · next promo =>
      simp only [allowed,Bool.and_eq_true,promo,if_true,decide_eq_true_eq] at ok
      exact (ok.1.1.2.2 (congrArg Prod.snd code)).elim
    · exact ih code
  | joint => intro code; simp at code

theorem price_bound {roof : Nat} {q : Pos} {l : Labels} {cs : Option Bool}
    (g : Valid roof q.board l) (sh : Shared cs q l) {s : Sq} {z : Kind}
    (occ : q.board s=some (white,z)) : priceFromHome s z ≤ (l s).paid := by
  have h := g.path _ _ occ
  obtain ⟨file,rank⟩ := white_base h
  rcases rank with base|low
  · exact Nat.le_trans (base_price file base (officer_journey h base).2.1)
      (sh.travel_bound occ base)
  by_cases ep : z=pawn
  · subst z
    obtain ⟨_,_,lo,hi,_,cost⟩ := journey_pawn_travel h
    simp only [priceFromHome,if_pos (And.intro lo hi)]
    unfold minMoves at cost
    split at cost <;> split <;> omega
  have nk : z≠king := by
    intro e; subst z; have := king_origin h rfl; omega
  have cost := journey_promotion h low ep
  have h5 : 5 ≤ (l s).paid := by omega
  cases z <;> first | contradiction | exact Nat.le_trans (Nat.min_le_left _ _) h5

/-- No parity restriction on the last move is needed for the mirrored trace. -/
theorem Trace.labor {roof : Nat} {p q : Pos} {l out : Labels} {ms : List Move}
    (tr : Trace roof p l ms q out) (good : Valid roof p.board l) :
    Valid roof q.board out ∧ mass roof .labor q.board out ≤ mass roof .labor p.board l +
      (↑((ms.length + (if p.turn then 1 else 0))/2 : Nat) : Int) := by
  induction tr with
  | nil => exact ⟨good,by omega⟩
  | @cons p q l out m ms k ok rest ih =>
    obtain ⟨endGood,lim⟩ := ih (valid_step good ok)
    refine ⟨endGood,?_⟩
    have h := localBound good ok .labor
    cases t : p.turn <;> simp [after,tariff,t] at lim h ⊢ <;> omega

theorem defender_labels {p q : Pos} {ms : List Move} (first : p=start ∨ p=darkStart)
    (run : play p ms=some q) :
    ∃ out, mass 0 .labor (mirror q).board out ≤ (↑((ms.length+1)/2 : Nat) : Int) ∧
      ∀ s z, q.board s=some (black,z) → defenderPrice s z ≤ (out (mirrorSq s)).paid := by
  have bounds : ∀ c, p.royal c ∈ squares := by
    intro c; rcases first with rfl|rfl <;> cases c <;> decide
  have startFlip : mirror p=start ∨ mirror p=darkStart := by
    rcases first with rfl|rfl
    · exact .inr mirror_start
    · exact .inl (by rw [←mirror_start,mirror_involutive])
  obtain ⟨out,tr⟩ := trace_of_play 0 birth (mirror_play run bounds)
  have good : Valid 0 (mirror p).board birth := by
    have same : (mirror p).board = start.board := by
      rcases startFlip with a|a <;> rw [a] <;> rfl
    rw [same]
    exact initial_valid _
  obtain ⟨fin,lim⟩ := tr.labor good
  obtain ⟨_,cs,share⟩ := tr.from_start startFlip
  refine ⟨out,?_,?_⟩
  · have zero : mass 0 .labor (mirror p).board birth = 0 := by
      rcases startFlip with a|a <;> rw [a] <;> exact initial_mass 0 (by decide) .labor
    rw [zero,List.length_map] at lim
    split at lim <;> omega
  · intro s z occ
    apply price_bound fin share
    change mirrorBoard q.board (mirrorSq s)=_
    rw [mirror_board,occ]; rfl

theorem mirror_total (f : Weight) : total (fun s => f (mirrorSq s)) = total f := by
  have row (x : Nat) :
      ((files.map (fun y => (x,y))).map (fun s => f (mirrorSq s))).sum =
      ((files.map (fun y => (x,y))).map f).sum := by
    change ([f (x,7),f (x,6),f (x,5),f (x,4),f (x,3),f (x,2),f (x,1),f (x,0)]).sum =
      ([f (x,0),f (x,1),f (x,2),f (x,3),f (x,4),f (x,5),f (x,6),f (x,7)]).sum
    simp only [List.sum_cons,List.sum_nil]
    omega
  have add (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Int.add_assoc]
  unfold total squares
  suffices gen : ∀ xs : List Nat,
      ((xs.flatMap fun x => files.map (fun y => (x,y))).map (fun s => f (mirrorSq s))).sum =
      ((xs.flatMap fun x => files.map (fun y => (x,y))).map f).sum from gen files
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.map_append,add,row,ih]

def priceAt (q : Pos) (s : Sq) : Int :=
  match q.board s with
  | some (false,z) => defenderPrice s z
  | _ => 0

theorem defenders_total {p q : Pos} {ms : List Move} (first : p=start ∨ p=darkStart)
    (run : play p ms=some q) : total (priceAt q) ≤ (↑((ms.length+1)/2 : Nat) : Int) := by
  obtain ⟨l,lim,cost⟩ := defender_labels first run
  apply Int.le_trans _ lim
  let f := fun s => value 0 .labor s ((mirror q).board s) (l s)
  change total (priceAt q) ≤ total f
  rw [←mirror_total f]
  apply mono_total
  intro s _
  unfold f priceAt
  change _ ≤ value 0 .labor _ (mirrorBoard q.board (mirrorSq s)) _
  rw [mirror_board]
  cases e : q.board s with
  | none => simp [value]
  | some u =>
    obtain ⟨c,z⟩ := u
    cases c with
    | true => simp [value,mirrorMan]
    | false => exact Int.ofNat_le.mpr (cost s z e)

#print axioms defenders_total
end Chess.Ledger
