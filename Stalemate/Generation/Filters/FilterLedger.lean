import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Filters.FilterHome
import Stalemate.Search.Victims.DeathWeighted

/-! Home-arrival discounts. For strong.h charge one ordinary unit against
    the ordinary drop ledger and the remaining price against the home
    ledger. For light.h the entire price is in the latter. -/
namespace Chess.Post
open Ledger Endpoint Generator.Cpp Cpp Kind
noncomputable section

def holding (strong : Bool) (price : Victim.Metric) : Rate := fun s u h =>
  if u.1=black then
    (max (zone 5 s) (price s u.2 h.origin - if strong then h.paid else 0) : Nat)
  else h.gifts

def wallet (strong : Bool) (price : Victim.Metric) (p : Pos) (l : Labels) :=
  stock (holding strong price) p.board l

def combined (strong : Bool) (price : Victim.Metric) (p : Pos) (l : Labels) :=
  wallet strong price p l + mass 5 .labor p.board l + mass 5 .losses p.board l

structure Edges (strong : Bool) (d : Surface) (price : Victim.Metric) : Prop where
  initial : ∀ a ∈ squares, ∀ k, Chess.start.board a=some (black,k) → price a k a=0
  edge : ∀ p k m l, Ledger.Valid 5 p.board l → allowed p k m=true → p.turn=black →
    price m.dst (bornKind p k m) (l m.src).origin ≤
      price m.src k (l m.src).origin + d.death m.dst + strong.toNat
  joint : ∀ sh a, price (transit black sh) rook a ≤ price (corner black sh) rook a
  high : ∀ s, 2≤s.2 → d.death s=1
  small : ∀ s, d.death s≤1

variable {p q : Pos} {l out : Labels} {ms : List Move}
    {strong : Bool} {price : Victim.Metric} {d : Surface} {k : Kind} {m : Move}

theorem zero (tr : Edges strong d price) :
    stock (holding strong price) start.board birth=0 := by
  have all : ∀ s ∈ squares, unit (holding strong price) s (start.board s) (birth s)=0 := by
    intro s hs
    cases hit : start.board s with
    | none => rfl
    | some u =>
      rcases u with ⟨c,k⟩
      cases c with
      | true => rfl
      | false =>
        simp [unit,holding,black,birth,tr.initial s hs k hit,Victim.zero_zone hit]
  change (squares.map (fun s => unit (holding strong price) s (start.board s) (birth s))).sum=0
  rw [List.map_congr_left (g:=fun _ => (0:Int)) all]
  exact zero_sum

theorem rook_free (tr : Edges strong d price) (l : Labels) (p : Pos) (m : Move) :
    rookGain (holding strong price) p l m ≤ 0 := by
  have free := tr.joint (short m) (l (corner black (short m))).origin
  cases turn : p.turn
  · simp [rookGain,holding,zone,transit,corner,back,black,Label.add,turn] at free ⊢
    arith
  · simp [rookGain,holding,Label.add,turn,black]

theorem gain_white (ok : allowed p k m=true) (side : p.turn=white) :
    holding strong price m.dst (p.turn,bornKind p k m) ((l m.src).add 1 (fee 5 p k m)) ≤
    holding strong price m.src (p.turn,k) (l m.src) +
    unit (holding strong price) (victim p k m) (p.board (victim p k m)) (l (victim p k m)) := by
  rw [Victim.fee_at ok]
  rcases enemy_only ok with h|⟨z,h⟩ <;>
    simp [holding,side,h,Ledger.mark,unit,white,black,Label.add] <;> arith

theorem gain_black (tr : Edges strong d price) (v : Ledger.Valid 5 p.board l)
    (ok : allowed p k m=true) (side : p.turn=black) :
    holding strong price m.dst (p.turn,bornKind p k m) ((l m.src).add 1 (fee 5 p k m)) ≤
    holding strong price m.src (p.turn,k) (l m.src) + (d.death m.dst:Int) := by
  have inc := tr.edge _ _ _ _ v ok side
  have z : zone 5 m.dst ≤ d.death m.dst := by
    unfold zone
    split
    · next h => rw [tr.high _ h.1]; exact Nat.le_refl _
    · arith
  cases strong <;> simp [holding,side,Label.add] at inc ⊢ <;> arith

theorem step (tr : Edges strong d price) (v : Ledger.Valid 5 p.board l)
    (ok : allowed p k m=true) (edge : p.turn=black → RealEdge d p l k m) :
    wallet strong price (after p k m) (record 5 p l k m) ≤
      wallet strong price p l + (if p.turn then 0 else 1) ∧
    combined strong price (after p k m) (record 5 p l k m) ≤
      combined strong price p l + 1 := by
  have joint : (if isCastle k m then rookGain (holding strong price) p l m else 0) ≤ 0 := by
    split
    · exact rook_free tr _ _ _
    · exact Int.le_refl _
  unfold combined wallet
  rw [stock_change _ ok,master_change 5 .labor l ok,master_change 5 .losses l ok]
  cases side : p.turn with
  | true =>
    have add := gain_white (price:=price) (strong:=strong) (l:=l) ok side
    rw [side] at add
    rcases enemy_only ok with h|⟨z,h⟩ <;>
      simp only [side,h,value,Bool.not_true,Label.add,if_true] at add ⊢ <;> arith
  | false =>
    have add := gain_black tr v ok side
    have atLeast : 0 ≤ unit (holding strong price) (victim p k m) (p.board (victim p k m))
      (l (victim p k m)) := by
      unfold unit holding; split <;> arith
    rw [side] at add
    have small := tr.small m.dst
    have pay := (edge side).2.2
    rcases enemy_only ok with h|⟨z,h⟩ <;>
      simp only [side,h,value,Bool.not_false,Label.add,Option.isSome_none,
        Option.isSome_some,Bool.false_eq_true,if_true,if_false,forall_const] at add atLeast pay ⊢ <;> arith

theorem total_cost (tr : Edges strong d price) (v : Ledger.Valid 5 p.board l)
    (played : Trace 5 p l ms q out) (turn : q.turn=white) (path : Corridor d p l ms) :
    wallet strong price q out ≤ wallet strong price p l + (((ms.length+1)/2:Nat):Int) ∧
    combined strong price q out ≤ combined strong price p l + ms.length := by
  induction played with
  | nil => simp
  | @cons p q l out m ms k ok rest ih =>
    obtain ⟨edge,tail⟩ := path.step ok
    obtain ⟨cost,both⟩ := step tr v ok edge
    obtain ⟨endCost,endBoth⟩ := ih (valid_step v ok) turn tail
    have parity := (history (.cons ok rest) v turn).2.1
    cases side : p.turn <;> simp [white,side] at cost parity ⊢ <;> arith

#print axioms total_cost
end
end Chess.Post
