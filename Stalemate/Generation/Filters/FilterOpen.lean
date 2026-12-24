import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Filters.FilterZero
namespace Chess.Post
open Ledger Endpoint Generator Generator.Cpp Cpp Kind Reconstruct
open Cpp.Victim (capped Opener First blackRate first_action)
noncomputable section

variable {strong : Bool} {d : Surface} {price : Victim.Metric} {p q : Pos}
    {l out : Labels} {ms : List Move} {k : Kind} {m : Move}

def scale (strong : Bool) : Int := 1+strong.toNat

def purse (price : Victim.Metric) (p : Pos) (l : Labels) :=
  stock (blackRate price) p.board l

def mixed (price : Victim.Metric) (p : Pos) (l : Labels) :=
  purse price p l + mass 5 .labor p.board l + mass 5 .losses p.board l

theorem lower_cap (tr : Edges strong d price) (cr : Nat) :
    Edges strong d (capped price cr) := by
  refine ⟨?_,?_,?_,tr.high,tr.small⟩
  · intro s hs z here; simp [capped,tr.initial s hs z here]
  · intro p k m l g ok side
    have h := tr.edge _ _ _ _ g ok side
    unfold capped
    split <;> arith
  · intro sh a
    have h := tr.joint sh a
    unfold capped
    split <;> arith

theorem blank (tr : Edges strong d price) (n : Nat) :
    purse price (startAt n) birth ≤ 0 := by
  have stock_le : stock (blackRate price) start.board birth ≤ stock (holding strong price) start.board birth := by
    apply mono_total
    intro t _
    cases start.board t with
    | none => exact Int.le_refl _
    | some u =>
      rcases u with ⟨c,z⟩
      cases c <;> simp [blackRate,holding,unit,black,birth] <;> arith
  rw [zero tr] at stock_le
  exact stock_le

theorem black_cost (tr : Edges strong d price)
    (ok : allowed p k m=true) (side : p.turn=black)
    {inc : Nat}
    (gain : price m.dst (bornKind p k m) (l m.src).origin ≤
      price m.src k (l m.src).origin + inc) :
    purse price (after p k m) (record 5 p l k m) ≤ purse price p l + inc := by
  have joint := tr.joint (short m) (l (corner black (short m))).origin
  unfold purse
  rw [stock_change _ ok]
  rcases enemy_only ok with h|⟨z,h⟩ <;>
    simp [blackRate,side,rookGain,unit,h,Label.add,black] at joint ⊢ <;>
    (try split) <;> arith

theorem white_cost (ok : allowed p k m=true) (side : p.turn=white) :
    purse price (after p k m) (record 5 p l k m) ≤ purse price p l ∧
    mixed price (after p k m) (record 5 p l k m) ≤ mixed price p l + 1 := by
  have low : purse price (after p k m) (record 5 p l k m) ≤ purse price p l :=
    Victim.white_loss ok side
  refine ⟨low,?_⟩
  unfold mixed
  rw [master_change 5 .labor l ok,master_change 5 .losses l ok]
  rcases enemy_only ok with h|⟨z,h⟩ <;>
    simp only [side,h,value,Bool.not_true,Label.add,white] <;> arith

theorem walk (tr : Edges strong d price) (v : Ledger.Valid 5 p.board l)
    (played : Trace 5 p l ms q out) (turn : q.turn=white) (path : Corridor d p l ms) :
    purse price q out ≤ purse price p l + scale strong * (((ms.length+1)/2:Nat):Int) ∧
    mixed price q out ≤ mixed price p l + (ms.length/2:Nat) +
      scale strong * (((ms.length+1)/2:Nat):Int) := by
  induction played with
  | nil => simp
  | @cons p q l out m ms k ok rest ih =>
    obtain ⟨edge,next⟩ := path.step ok
    obtain ⟨cash,both⟩ := ih (valid_step v ok) turn next
    have parity := (history (.cons ok rest) v turn).2.1
    cases side : p.turn
    · have change : price m.dst (bornKind p k m) (l m.src).origin ≤
          price m.src k (l m.src).origin + (d.death m.dst+strong.toNat) := by
        rw [← Nat.add_assoc]
        exact tr.edge _ _ _ _ v ok side
      have move := black_cost tr ok side change
      have small := tr.small m.dst
      have inc : mixed price (after p k m) (record 5 p l k m) ≤ mixed price p l + scale strong := by
        have cover := (edge side).2.2
        unfold mixed scale
        rw [master_change 5 .labor l ok,master_change 5 .losses l ok]
        rcases enemy_only ok with h|⟨z,h⟩ <;>
          simp only [h,side,value,Bool.not_false,Label.add,Option.isSome_some,forall_const] at cover ⊢ <;> arith
      cases strong <;> simp [scale,side,white] at cash both parity move inc ⊢ <;> arith
    · obtain ⟨low,high⟩ := white_cost (l:=l) (price:=price) ok side
      cases strong <;> simp [scale,side,white] at cash both parity ⊢ <;> arith

def earned (strong : Bool) (price : Victim.Metric) (p : Pos) (l : Labels)
    (ms : List Move) (q : Pos) (out : Labels) (k : Nat) :=
  purse (capped price k) q out + scale strong - k ≤
    purse (capped price k) p l + scale strong * (((ms.length+1)/2:Nat):Int) ∧
  mixed (capped price k) q out + scale strong - k ≤
    mixed (capped price k) p l + (ms.length/2:Nat) + scale strong * (((ms.length+1)/2:Nat):Int)

theorem after_start (tr : Edges strong d price) (cr : Nat) (initial : First p l)
    (v : Ledger.Valid 5 p.board l) (played : Trace 5 p l (m::ms) q out) (turn : q.turn=white)
    (path : Corridor d p l (m::ms)) :
    earned strong price p l (m::ms) q out cr := by
  have parity := (history played v turn).2.1
  cases played with
  | @cons _ _ _ _ _ _ k ok rest =>
    obtain ⟨id,side,quiet⟩ := first_action initial ok
    have gain := black_cost (l:=l) (inc:=cr) (lower_cap tr cr) ok side
      (by simp only [capped,if_pos id]; arith)
    have inc : mixed (capped price cr) (after p k m) (record 5 p l k m) ≤
        mixed (capped price cr) p l + cr := by
      unfold mixed
      rw [master_change 5 .labor l ok,master_change 5 .losses l ok]
      simp only [side,quiet,value,black]
      arith
    have later := walk (lower_cap tr cr) (valid_step v ok) rest turn (path.step ok).2
    cases strong <;> simp [earned,scale,side,white,black] at later parity ⊢ <;> arith

theorem opened (tr : Edges strong d price) (cr : Nat) (first : p=start ∨ p=darkStart)
    (played : Trace 5 p birth ms q out) (turn : q.turn=white)
    (len : 2 ≤ ms.length) (path : Corridor d p birth ms) :
    earned strong price p birth ms q out cr := by
  cases ms with
  | nil => contradiction
  | cons m ms =>
    rcases first with rfl|rfl
    · cases ms with
      | nil => contradiction
      | cons next rest =>
        have parity := (history played (initial_valid 5) turn).2.1
        cases played with
        | cons ok tail =>
          have cost := white_cost (l:=birth) (price:=capped price cr) ok (by rfl)
          have openCost := after_start tr cr (.inr ⟨_,_,ok,rfl,rfl⟩)
            (valid_step (initial_valid 5) ok) tail turn (path.step ok).2
          cases strong <;>
            simp [earned,scale,show start.turn=white from rfl] at parity ⊢ openCost <;> arith
    · exact after_start tr cr (.inl ⟨rfl,rfl⟩) (initial_valid 5) played turn path

#print axioms opened
end
end Chess.Post
