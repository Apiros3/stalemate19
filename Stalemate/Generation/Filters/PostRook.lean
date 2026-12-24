import Stalemate.Generation.Filters.FilterPeople
import Stalemate.Search.Victims.DeathMetric
/-! In the capture filter a zero-cost rook transition is only required
    for the original rook on the correct side of an actual castle. -/
namespace Chess.Post.Guard
open Ledger Kind Cpp Cpp.Victim Cpp.Deaths
noncomputable section

def Past (q : Pos) (l : Labels) :=
  ∃ p ms, (p=start ∨ p=darkStart) ∧ Trace 5 p birth ms q l

variable {p q : Pos} {l out : Labels} {ms : List Move} {k : Kind} {m : Move}
  {f : Surface} {price : Metric}

theorem extend (tr : Trace 5 p l ms q out) (ok : allowed q k m = true) :
    Trace 5 p l (ms ++ [m]) (after q k m) (record 5 q out k m) := by
  induction tr with
  | nil => exact .cons ok .nil
  | cons step _ ih => exact .cons step (ih ok)

theorem original (past : Past q l) (ok : allowed q k m=true)
    (cast : isCastle k m=true) (side : q.turn=black) :
    (l (corner black (short m))).origin=corner black (short m) := by
  obtain ⟨p,_,first,tr⟩ := past
  have bounds : ∀ c, p.royal c ∈ squares := by
    intro c; rcases first with rfl|rfl <;> cases c <;> decide
  have init : mirror p=start ∨ mirror p=darkStart := by
    rcases first with rfl|rfl
    · exact .inr mirror_start
    · exact .inl (by rw [←mirror_start,mirror_involutive])
  obtain ⟨r,mt,agree⟩ := mirror_trace (r:=birth) tr bounds (fun _ => ⟨rfl,rfl⟩)
  have prist := (mt.from_start init).1
  have right := castle_right ok cast
  rw [side] at right
  have whiteRight : (mirror q).rights white (short m) = true := right
  have pos := (prist _ whiteRight).2.2
  have aa := (agree (corner black (short m))).2
  have cc : mirrorSq (corner black (short m)) = corner white (short m) := by cases short m <;> rfl
  rw [cc,pos] at aa
  exact mirror_inj.mp (aa.trans cc.symm)

structure Safe (f : Surface) (price : Metric) : Prop where
  start : ∀ s ∈ squares, ∀ k, Chess.start.board s=some (black,k) → price s k s=0
  edge : ∀ p k m, allowed p k m=true → p.turn=black → Fixed f p → Fixed f (after p k m) →
    ∀ a, price m.dst (bornKind p k m) a ≤ price m.src k a + stepCost f.death k m
  joint : ∀ sh, price (transit black sh) rook (corner black sh) ≤
    price (corner black sh) rook (corner black sh)

theorem rook_free (tr : Safe f price) (past : Past p l) (ok : allowed p k m=true)
    (cast : isCastle k m=true) : rookGain (holdings price) p l m ≤ 0 := by
  cases turn : p.turn
  · have same := original past ok cast turn
    have free := tr.joint (short m)
    simp only [rookGain,turn,holdings,Label.add,show false=black from rfl,same]
    simp [zone,transit,corner,back,black] at free ⊢
    omega
  · simp [rookGain,holdings,Label.add,turn,black]

theorem gain_black (tr : Safe f price) (high : ∀ s : Sq, 2 ≤ s.2 → 1 ≤ f.death s)
    (v : Valid 5 p.board l) (ok : allowed p k m=true) (side : p.turn=black)
    (edge : RealEdge f p l k m) :
    holdings price m.dst (p.turn,bornKind p k m) ((l m.src).add 1 (fee 5 p k m)) ≤
    holdings price m.src (p.turn,k) (l m.src) + (Cpp.charge p l k m : Int) := by
  have inc := tr.edge p k m ok side edge.1 edge.2.1 (l m.src).origin
  have z := zone_le (m:=m) (k:=k) high
  have pay := Nat.le_trans (step_below f k m) (paid_edge v ok side edge).2
  simp only [holdings,side,Label.add,if_true]
  omega

theorem balance_step (past : Past p l) (tr : Safe f price)
    (high : ∀ s : Sq, 2 ≤ s.2 → 1 ≤ f.death s) (v : Valid 5 p.board l)
    (ok : allowed p k m=true) (edge : p.turn=black → RealEdge f p l k m) :
    balanceAt price (after p k m) (record 5 p l k m) ≤
    balanceAt price p l + (if p.turn then 1 else 2) := by
  have joint : (if isCastle k m then rookGain (holdings price) p l m else 0) ≤ 0 := by
    split
    · exact rook_free tr past ok (by assumption)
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

theorem balance_trace (past : Past p l) (tr : Safe f price)
    (high : ∀ s : Sq, 2 ≤ s.2 → 1 ≤ f.death s) (v : Valid 5 p.board l)
    (played : Trace 5 p l ms q out) (turn : q.turn=white) (path : Corridor f p l ms) :
    balanceAt price q out ≤ balanceAt price p l + (ms.length/2:Nat) +
      2*(((ms.length+1)/2:Nat):Int) := by
  induction played with
  | nil => simp
  | @cons p q l out m ms k ok rest ih =>
    obtain ⟨edge,tail⟩ := path.step ok
    have inc := balance_step past tr high v ok edge
    obtain ⟨i,pre,first,moves⟩ := past
    have later := ih ⟨i,pre++[m],first,extend moves ok⟩ (valid_step v ok) turn tail
    have parity := (history (.cons ok rest) v turn).2.1
    cases side : p.turn <;> simp [white,side] at inc parity ⊢ <;> omega

#print axioms balance_trace
end
end Chess.Post.Guard
