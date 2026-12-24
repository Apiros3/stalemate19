import Stalemate.Generation.Matching.PayMark
import Stalemate.Generation.Matching.PayLink
/-! Four simultaneous accounting inequalities. A regular quiet move is
one whose endpoint cannot be credited as Black's opening. The combined
balance reserves one credit at an advanced square so a later pawn capture
can draw on it. -/
namespace Chess.Post.Match.Proof
open Ledger Kind Cpp Cpp.Survivor Endpoint Generator.Cpp Reconstruct
noncomputable section
variable {p q : Pos} {l r out : Labels} {s t i : Sq} {k z : Kind}
  {m : Move} {ms : List Move} {row : Raw} {cs rem : Option Bool} {n : Nat}
  {st : GState} {sub : List Sq} {b : Sq → Option Sq}

inductive Pot
  | victims
  | quiet
  | regular
  | both
  deriving DecidableEq

def whiteRate : Pot → Label → Int
  | .victims, a => a.paid
  | .quiet, _ | .regular, _ => -1
  | .both, a => (a.paid:Int)+a.gifts-1

def blackRate : Pot → Sq → Pay → Nat
  | .victims, _, a => a.cost
  | .quiet, _, a => a.quietCost
  | .regular, _, a => if a.opens then 0 else a.quietCost
  | .both, x, a => max (zone 5 x) (a.cost + a.quietCost)

def unitPrice (row : Raw) (b : Sq → Option Sq) (c : Pot) : Rate := fun x u a =>
  if u.1 then whiteRate c a
  else (blackRate c x (offer row x u.2 (ticket a.origin u.2) (b x)):Int)

def ledger (row : Raw) (b : Sq → Option Sq) (c : Pot) (p : Pos) (l : Labels) :=
  stock (unitPrice row b c) p.board l

def blackBudget : Pot → Int
  | .victims => 0
  | _ => 1

def whiteBudget : Pot → Int
  | .victims | .both => 1
  | _ => 0

/-- The trace records whether Black still has its opening move.
    This avoids comparing two entire position or label functions. -/
def award (c : Pot) (p : Pos) (pending : Bool) :=
  if p.turn then whiteBudget c
  else if c=.regular ∧ pending=true then 0 else blackBudget c

variable {c : Pot} {pending : Bool}

theorem zero_at (dist : moves s k (ticket i k)=0) (low : zone 5 s=0) :
    blackRate c s (offer row s k (ticket i k) none)=0 := by
  cases c <;> simp [blackRate,offer,linkPrice,Pay.quietCost,Pay.quiet,dist,low]

theorem no_change (ok : allowed p k m=true) :
    stock (unitPrice row (next b l p k m) c) p.board l =
      stock (unitPrice row b c) p.board l := by
  unfold stock
  congr 1
  apply List.map_congr_left
  intro x _
  cases h : p.board x with
  | none => rfl
  | some u =>
    obtain ⟨side,z⟩ := u
    cases side
    · simp only [unit,unitPrice,unchanged (b:=b) (l:=l) ok h]
    · rfl

theorem rook_cost (past : Guard.Past p l) (ok : allowed p k m=true) :
    (if isCastle k m then rookGain (unitPrice row (next b l p k m) c) p l m else 0) ≤ 0 := by
  split
  · next castle =>
    cases side : p.turn
    · have same := Guard.original past ok castle side
      have tr := joint_clear (b:=b) (l:=l) ok side castle
      have free : blackRate c (transit black (short m))
          (offer row (transit black (short m)) rook (ticket (corner black (short m)) rook) none)=0 :=
        zero_at (rook_zero _) (by cases short m <;> rfl)
      change p.turn=black at side
      simp only [rookGain,unitPrice,side,Label.add,same,tr,black,Bool.false_eq_true,if_false] at free ⊢
      omega
    · cases c <;> simp [rookGain,unitPrice,side,Label.add,whiteRate]
  · exact Int.le_refl _

theorem move_le (past : Guard.Past p l) (ok : allowed p k m=true)
    (inc : let rate := unitPrice row (next b l p k m) c
          rate m.dst (p.turn,bornKind p k m) ((l m.src).add 1 (fee 5 p k m)) ≤
            rate m.src (p.turn,k) (l m.src) +
            unit rate (victim p k m) (p.board (victim p k m)) (l (victim p k m)) +
            award c p pending) :
    ledger row (next b l p k m) c (after p k m) (record 5 p l k m) ≤
      ledger row b c p l + award c p pending := by
  unfold ledger
  rw [stock_change _ ok,no_change ok]
  have extra := rook_cost (b:=b) (row:=row) (c:=c) past ok
  dsimp only at inc
  omega

theorem white_move (past : Guard.Past p l) (ok : allowed p k m=true) (side : p.turn=white) :
    ledger row (next b l p k m) c (after p k m) (record 5 p l k m) ≤
      ledger row b c p l + award c p pending := by
  apply move_le past ok
  rw [payment]
  rcases enemy_only ok with empty|⟨_,taken⟩ <;> cases c <;>
    simp only [side,unitPrice,unit,Ledger.mark, *,white,Bool.not_true,whiteRate,blackRate,award,
      whiteBudget,if_true,Bool.false_eq_true,if_false,Label.add] <;> omega

theorem zone_paid (g : Ledger.Valid 5 p.board l)
    (ok : allowed p k m=true) (taken : p.board (victim p k m)=some (white,z)) :
    zone 5 m.dst ≤ (l (victim p k m)).paid := by
  unfold zone
  split
  · next rank =>
    apply away_paid (g.path _ _ taken)
    by_cases ep : takeEP p k m=true
    · rw [victim,if_pos ep]
      have r := (ep_facts ok ep).2.2.2.2.2.2
      simp only
      omega
    · rw [victim,if_neg ep]
      exact rank.1
  · exact Nat.zero_le _

def landing (row : Raw) (p : Pos) (l : Labels) (k : Kind) (m : Move) :=
  offer row m.dst (bornKind p k m) (tag l p k m) (mark l p k m)

theorem quiet_landing (empty : p.board (victim p k m)=none) :
    (landing row p l k m).cost=0 ∧ (landing row p l k m).quietCost≤1 := by
  simp [landing,offer,mark,Groups.arrival,empty,linkPrice,Pay.quietCost]
  split <;> omega

theorem open_landing (first : Victim.First p l) (ok : allowed p k m=true) :
    blackRate .regular m.dst (landing row p l k m)=0 := by
  have empty := (Victim.first_action first ok).2.2
  rcases first_opens first ok with zero|flag <;>
    simp [blackRate,landing,offer,mark,Groups.arrival,empty,Pay.quietCost,Pay.quiet, *]

theorem taken_landing (side : p.turn=black) (paid : Covered row p l k m)
    (occ : p.board (victim p k m)=some (white,z)) :
    (landing row p l k m).cost ≤ (l (victim p k m)).paid ∧
      (landing row p l k m).quietCost=0 := by
  have h := paid side _ occ
  unfold landing mark
  split
  · next zero => simp [offer,linkPrice,Pay.quietCost,Pay.quiet,zero]
  · simpa [offer,linkPrice,Groups.arrival,occ,Pay.quietCost,Pay.quiet] using h

theorem black_move (past : Guard.Past p l) (g : Ledger.Valid 5 p.board l)
    (ok : allowed p k m=true) (side : p.turn=black) (paid : Covered row p l k m)
    (fresh : pending=true → Victim.First p l) :
    ledger row (next b l p k m) c (after p k m) (record 5 p l k m) ≤
      ledger row b c p l + award c p pending := by
  apply move_le past ok
  have nonneg : 0 ≤ unitPrice row (next b l p k m) c m.src (p.turn,k) (l m.src) := by
    simp [unitPrice,side,black]
  apply Int.le_trans _ (by
    rw [Int.add_assoc]
    exact Int.le_add_of_nonneg_left nonneg)
  have amt :
      unitPrice row (next b l p k m) c m.dst (p.turn,bornKind p k m)
        ((l m.src).add 1 (fee 5 p k m)) = (blackRate c m.dst (landing row p l k m):Int) := by
    simp [unitPrice,next,side,black,Label.add,landing,tag]
  rw [amt]
  have high : zone 5 m.dst ≤ 1 := by unfold zone; split <;> decide
  rcases enemy_only ok with empty|⟨z,taken⟩
  · obtain ⟨cost,lim⟩ := quiet_landing (l:=l) (row:=row) empty
    by_cases special : c=.regular ∧ pending=true
    · obtain ⟨rfl,due⟩ := special
      simp [open_landing (fresh due) ok,award,side,black,due,empty,unit]
    · simp only [empty,unit,award,side,black,Bool.false_eq_true,if_false,if_neg special]
      cases c <;> simp only [blackRate,blackBudget] <;> (try split) <;> omega
  · rw [side] at taken
    change p.board (victim p k m)=some (white,z) at taken
    obtain ⟨cost,zero⟩ := taken_landing side paid taken
    have lo := zone_paid g ok taken
    have no : pending≠true := by
      intro h
      rw [(Victim.first_action (fresh h) ok).2.2] at taken
      contradiction
    cases c <;> simp [award,side,black,no,unitPrice,taken,white,unit,blackRate,whiteRate,
       blackBudget,zero] <;> omega

theorem step (past : Guard.Past p l) (g : Ledger.Valid 5 p.board l)
    (ok : allowed p k m=true) (paid : Covered row p l k m) (c : Pot)
    (fresh : pending=true → (p=start ∧ l=birth) ∨ Victim.First p l) :
    ledger row (next b l p k m) c (after p k m) (record 5 p l k m) ≤
      ledger row b c p l + award c p pending := by
  cases side : p.turn with
  | false =>
    apply black_move past g ok side paid
    intro due
    exact (fresh due).resolve_left (fun h => by rw [h.1] at side; contradiction)
  | true => exact white_move past ok side

#print axioms step
end
end Chess.Post.Match.Proof

