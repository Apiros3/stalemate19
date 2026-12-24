import Stalemate.Search.Victims.DeathLower

/-! Accounting for mob/capture.h. Each quiet move costs two. A capture
    may instead use the computed victim entry on its landing square.
    A surviving White pawn keeps the credit paid by men it captured. -/
namespace Chess.Cpp.Victim
open Ledger Deaths Survivor Reconstruct Generator.Cpp Groups Endpoint Kind
noncomputable section

abbrev Metric := Sq → Kind → Sq → Nat

def stepCost (cost : Sq → Nat) (k : Kind) (m : Move) :=
  if isCastle k m=true ∨ k=pawn ∧ m.src.1=m.dst.1 then 2 else min 2 (cost m.dst)

structure Triangle (f : Surface) (price : Metric) : Prop where
  start : ∀ s ∈ squares, ∀ k, Chess.start.board s=some (black,k) → price s k s=0
  edge : ∀ p k m, allowed p k m=true → p.turn=black → Fixed f p → Fixed f (after p k m) →
    ∀ a, price m.dst (bornKind p k m) a ≤ price m.src k a + stepCost f.death k m
  joint : ∀ sh a, price (transit black sh) rook a ≤ price (corner black sh) rook a

def holdings (price : Metric) : Rate := fun s u h =>
  if u.1=black then (max (zone 5 s) (price s u.2 h.origin) : Nat) else h.gifts

def balanceAt (price : Metric) (p : Pos) (l : Labels) :=
  stock (holdings price) p.board l + mass 5 .labor p.board l + 2 * mass 5 .losses p.board l

variable {f : Surface} {price : Metric} {p q : Pos} {l out : Labels} {ms : List Move}
  {k : Kind} {m : Move} {s : Sq}

theorem step_below (f : Surface) (k : Kind) (m : Move) :
    1+2*stepCost f.death k m ≤ toll f k m := by
  simp only [stepCost,toll]
  by_cases cs : isCastle k m=true
  · simp [cs]
  · by_cases kp : k=pawn
    · by_cases file : m.src.1=m.dst.1 <;> simp [cs,kp,file,isCastle] <;> omega
    · simp [cs,kp]

theorem fee_at (ok : allowed p k m=true) :
    fee 5 p k m = Ledger.mark 5 p.board (victim p k m) := by
  by_cases ep : takeEP p k m=true
  · simp [fee,victim,ep,Ledger.mark,(ep_facts ok ep).2.1]
  · simp [fee,victim,ep]

theorem zone_le (high : ∀ s, 2 ≤ s.2 → 1 ≤ f.death s) :
    zone 5 m.dst ≤ stepCost f.death k m := by
  unfold zone stepCost
  split
  · next h =>
    have lo := high _ h.1
    split <;> omega
  · omega

theorem rook_free (tr : Triangle f price) (l : Labels) (p : Pos) (m : Move) :
    rookGain (holdings price) p l m ≤ 0 := by
  have free := tr.joint (short m) (l (corner black (short m))).origin
  cases turn : p.turn
  · simp [rookGain,holdings,zone,transit,corner,back,black,Label.add,turn] at free ⊢
    omega
  · simp [rookGain,holdings,Label.add,turn,black]

theorem gain_white (ok : allowed p k m=true) (side : p.turn=white) :
    holdings price m.dst (p.turn,bornKind p k m) ((l m.src).add 1 (fee 5 p k m)) ≤
    holdings price m.src (p.turn,k) (l m.src) +
    unit (holdings price) (victim p k m) (p.board (victim p k m)) (l (victim p k m)) := by
  rw [fee_at ok]
  rcases enemy_only ok with h|⟨z,h⟩ <;>
    simp [holdings,side,h,Ledger.mark,unit,white,black,Label.add] <;> omega

theorem gain_black (tr : Triangle f price) (high : ∀ s : Sq, 2 ≤ s.2 → 1 ≤ f.death s)
    (v : Valid 5 p.board l) (ok : allowed p k m=true) (side : p.turn=black)
    (edge : RealEdge f p l k m) :
    holdings price m.dst (p.turn,bornKind p k m) ((l m.src).add 1 (fee 5 p k m)) ≤
    holdings price m.src (p.turn,k) (l m.src) + (Cpp.charge p l k m : Int) := by
  have inc := tr.edge p k m ok side edge.1 edge.2.1 (l m.src).origin
  have z := zone_le (m:=m) (k:=k) high
  have pay := Nat.le_trans (step_below f k m) (paid_edge v ok side edge).2
  simp only [holdings,side,Label.add,if_true]
  omega

theorem balance_step (tr : Triangle f price)
    (high : ∀ s : Sq, 2 ≤ s.2 → 1 ≤ f.death s) (v : Valid 5 p.board l)
    (ok : allowed p k m=true) (edge : p.turn=black → RealEdge f p l k m) :
    balanceAt price (after p k m) (record 5 p l k m) ≤
    balanceAt price p l + (if p.turn then 1 else 2) := by
  have joint : (if isCastle k m then rookGain (holdings price) p l m else 0) ≤ 0 := by
    split
    · exact rook_free tr _ _ _
    · exact Int.le_refl _
  unfold balanceAt
  rw [stock_change _ ok,master_change 5 .labor l ok,master_change 5 .losses l ok]
  cases side : p.turn with
  | true =>
    have add := gain_white (price:=price) (l:=l) ok side
    rw [side] at add
    rcases enemy_only ok with h|⟨z,h⟩ <;>
      simp only [side,h,value,Bool.not_true,Label.add,if_true] at add ⊢ <;> omega
  | false =>
    have add := gain_black tr high v ok side (edge side)
    have atLeast : 0 ≤ unit (holdings price) (victim p k m) (p.board (victim p k m))
      (l (victim p k m)) := by
      unfold unit holdings; split <;> omega
    rw [side] at add
    rcases enemy_only ok with h|⟨z,h⟩ <;>
      simp only [Cpp.charge,side,h,value,Bool.not_false,Label.add,Option.isSome_none,
        Option.isSome_some,Bool.false_eq_true,if_true,if_false] at add atLeast ⊢ <;> omega

theorem balance_trace (tr : Triangle f price)
    (high : ∀ s : Sq, 2 ≤ s.2 → 1 ≤ f.death s) (v : Valid 5 p.board l)
    (played : Trace 5 p l ms q out) (turn : q.turn=white) (path : Corridor f p l ms) :
    balanceAt price q out ≤ balanceAt price p l + (ms.length/2:Nat) +
      2*(((ms.length+1)/2:Nat):Int) := by
  induction played with
  | nil => simp
  | @cons p q l out m ms k ok rest ih =>
    obtain ⟨edge,tail⟩ := path.step ok
    have inc := balance_step tr high v ok edge
    have later := ih (valid_step v ok) turn tail
    have parity := (history (.cons ok rest) v turn).2.1
    cases side : p.turn <;> simp [white,side] at inc parity ⊢ <;> omega

#print axioms balance_trace
end
end Chess.Cpp.Victim
