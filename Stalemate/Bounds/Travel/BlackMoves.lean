import Stalemate.Generation.Signatures

/-!
Every legal Black move gives one ordinary priced step, including the king
step in a castle. Castling additionally moves the rook for free. The
finite checker accepts arbitrary potentials; the only assumption about
an additional edge filter is that it admits the move being analyzed.
No precomputed adjacency table or graph generator is trusted.
-/
namespace Chess.Routes
open Kind Ledger

abbrev Potential := Kind → Sq → Nat
abbrev Extras := Kind → Sq → Sq → Nat
abbrev Permit := Kind → Sq → Sq → Bool

/-- Empty-board geometry, excluding the castling rook transfer. -/
def shape (k : Kind) (s t : Sq) : Bool :=
  match k with
  | pawn =>
    if s.1=t.1 then
      nextRank black s.2 t.2 || decide (s.2=home black) && nextRank black (front black) t.2
    else nextRank black s.2 t.2 && one s.1 t.1
  | knight => one s.1 t.1 && two s.2 t.2 || two s.1 t.1 && one s.2 t.2
  | bishop => diag s t
  | rook => orth s t
  | queen => orth s t || diag s t
  | king => near s.1 t.1 && near s.2 t.2 ||
    decide (s=(4,7) ∧ (t=(6,7) ∨ t=(2,7)))

/-- Demand all four promotion alternatives, and do not require a pawn
    on the promotion rank. -/
def reward (v : Potential) (k : Kind) (t : Sq) : Nat :=
  if promotes black k t then max (max (v knight t) (v bishop t)) (max (v queen t) (v rook t))
  else v k t

def kinds : List Kind := [pawn,knight,bishop,rook,queen,king]

def rookFree (v : Potential) : Bool :=
  [false,true].all fun sh => decide (v rook (transit black sh) ≤ v rook (corner black sh))

/-- Check by destination. Most target potentials are no larger than the
    minimum price, which discharges all incoming edges at once. -/
def checkWith (v : Potential) (f : Sq → Nat) (bonus : Extras) (use : Permit) : Bool :=
  rookFree v && kinds.all fun k => squares.all fun t =>
    let cost := reward v k t
    decide (cost ≤ f t) || squares.all fun s =>
      !(shape k s t) || !(use k s t) || decide (cost ≤ v k s + f t + bonus k s t)

def check (v : Potential) (f : Sq → Nat) : Bool :=
  checkWith v f (fun _ _ _ => 0) (fun _ _ _ => true)

variable {v : Potential} {f : Sq → Nat} {bonus : Extras} {use : Permit}
    {p : Pos} {m : Move} {k : Kind}

theorem shape_of_move (ok : allowed p k m=true) (turn : p.turn=black) :
    shape k m.src m.dst = true := by
  have oks := ok
  simp only [allowed,Bool.and_eq_true] at oks
  have ps := oks.1.2
  by_cases ep : k=pawn
  · subst k
    simp only [pseudo,if_true,pawnOK,turn] at ps
    unfold shape
    split at ps
    · next e =>
      simp only [e,if_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ps ⊢
      rcases ps.2 with one|⟨init,two⟩
      · exact .inl one
      · exact .inr ⟨init.1,two⟩
    · next e =>
      simp only [if_neg e]
      exact ((Bool.and_eq_true ..).mp ps).1
  by_cases cast : isCastle k m=true
  · obtain ⟨hk,src,dst,_⟩ := castle_info ok cast
    rw [hk,shape,src,dst,turn]; cases short m <;> decide
  simp only [pseudo,if_neg ep,if_neg cast,attacks] at ps
  have edge := (Bool.and_eq_true ..).mp ps |>.2
  cases k with
  | pawn => contradiction
  | knight => exact edge
  | king => exact (Bool.or_eq_true ..).mpr (.inl edge)
  | bishop | rook | queen => exact (Bool.and_eq_true ..).mp edge |>.1

theorem reward_of_move (v : Potential) (ok : allowed p k m=true) (turn : p.turn=black) :
    v (bornKind p k m) m.dst ≤ reward v k m.dst := by
  unfold bornKind reward; rw [turn]
  split
  · next pr =>
    simp only [allowed,Bool.and_eq_true] at ok
    have prom := ok.1.1.2
    rw [turn,if_pos pr] at prom
    obtain ⟨a,b⟩ := of_decide_eq_true prom
    cases e : m.promote <;> first | contradiction | omega
  · exact Nat.le_refl _

theorem rook_price (cert : rookFree v=true) (sh : Bool) :
    v rook (transit black sh) ≤ v rook (corner black sh) :=
  of_decide_eq_true (List.all_eq_true.mp cert sh (by cases sh <;> simp))

theorem priceWith (cert : checkWith v f bonus use=true)
    (ok : allowed p k m=true) (turn : p.turn=black) (permitted : use k m.src m.dst=true) :
    v (bornKind p k m) m.dst ≤ v k m.src + f m.dst + bonus k m.src m.dst ∧
    (isCastle k m=true → v rook (transit black (short m)) ≤ v rook (corner black (short m))) := by
  obtain ⟨rookOk,checked⟩ := (Bool.and_eq_true ..).mp cert
  refine ⟨Nat.le_trans (reward_of_move v ok turn) ?_, fun _ => rook_price rookOk _⟩
  have geom := shape_of_move ok turn
  simp only [allowed,Bool.and_eq_true,inside,decide_eq_true_eq] at ok
  have src := (mem_squares m.src).mpr ok.1.1.1.1.1.1
  have dst := (mem_squares m.dst).mpr ok.1.1.1.1.1.2
  have mem : k ∈ kinds := by cases k <;> decide
  have byKind := List.all_eq_true.mp checked k mem
  have byTarget := List.all_eq_true.mp byKind m.dst dst
  rcases (Bool.or_eq_true ..).mp byTarget with free|later
  · have c := of_decide_eq_true free; omega
  · have checkedEdge := List.all_eq_true.mp later m.src src
    simpa only [geom,permitted,Bool.not_true,Bool.false_or,decide_eq_true_eq] using checkedEdge

theorem price (cert : check v f=true) (ok : allowed p k m=true) (turn : p.turn=black) :
    v (bornKind p k m) m.dst ≤ v k m.src + f m.dst ∧
    (isCastle k m=true → v rook (transit black (short m)) ≤ v rook (corner black (short m))) := by
  unfold check at cert
  exact priceWith cert ok turn rfl

#print axioms price
end Chess.Routes
