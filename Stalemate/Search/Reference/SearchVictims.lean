import Stalemate.Search.Reference.SearchSlack
import Stalemate.Search.Reference.SearchNeed
namespace Chess.Cpp
open Kind Ledger

/-- Work done by living men whose original identities are named as survivors.
    A capture can only decrease this quantity. -/
def survivorRate (tg : Targets) : Rate := fun _ u x =>
  if u.1 && (tg x.origin).isSome then (x.paid : Int) else 0

def labor (tg : Targets) (p : Pos) (l : Labels) :=
  stock (survivorRate tg) p.board l

def AllNamed (tg : Targets) (q : Pos) (out : Labels) :=
  ∀ s ∈ squares, ∀ k, q.board s=some (white,k) → tg (out s).origin ≠ none

variable {p q : Pos} {l out : Labels} {ms : List Move} {k : Kind}
  {m : Move} {tg : Targets} {pending : Option Bool}

theorem labor_zero (tg : Targets) (p : Pos) : labor tg p birth = 0 := by
  unfold labor stock
  induction squares with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    cases p.board s <;> simp [unit,survivorRate,birth]

theorem labor_final (named : AllNamed tg q out) :
    labor tg q out = mass 5 .labor q.board out := by
  unfold labor stock mass
  congr 1
  apply List.map_congr_left
  intro s hs
  cases h : q.board s with
  | none => rfl
  | some u =>
    obtain ⟨c,z⟩ := u
    cases c
    · rfl
    · have name := named s hs z h
      cases e : tg (out s).origin with
      | none => contradiction
      | some t => simp [unit,survivorRate,value,e]

theorem labor_move (ok : allowed p k m=true) (tg : Targets) (l : Labels) :
    labor tg (after p k m) (record 5 p l k m) + consumes tg p l k m ≤
    labor tg p l + if p.turn then 1 else 0 := by
  have nonneg : 0 ≤ unit (survivorRate tg) (victim p k m) (p.board (victim p k m))
      (l (victim p k m)) := by
    unfold unit survivorRate
    split <;> try omega
  have rook0 : rookGain (survivorRate tg) p l m=0 := by simp [rookGain,survivorRate,Label.add]
  unfold labor
  rw [stock_change _ ok]
  simp only [rook0,ite_self,Int.add_zero,consumes]
  generalize hx : unit (survivorRate tg) (victim p k m) (p.board (victim p k m))
      (l (victim p k m)) = z at nonneg ⊢
  cases side : p.turn <;> cases req : tg (l m.src).origin <;>
    simp [survivorRate,req,Label.add] <;> (try split) <;> omega

theorem Plans.labor_budget (pl : Plans pending p l ms q out)
    (g : Valid 5 p.board l) (turn : q.turn=white) (tg : Targets) :
    labor tg q out + sumConsumes tg p l ms ≤ labor tg p l + (ms.length/2:Nat) := by
  induction pl with
  | nil => simp [sumConsumes]
  | @cons p q l out m ms k rem ok tail ih =>
    specialize ih (valid_step g ok) turn
    have a := labor_move ok tg l
    rw [sumConsumes_cons _ _ _ ok,half_step g ok tail turn]
    cases s : p.turn <;> simp only [s,if_true,Bool.false_eq_true,if_false] at a ⊢ <;> omega

theorem Plans.victim_budget {r : Config} {c : Side} {w a delta : Nat}
    (pl : Plans r.castle {start with turn:=c} birth ms q out)
    (turn : q.turn=white) (named : AllNamed r.tg q out)
    (clock : w-delta = ms.length/2)
    (spent : (w-delta:Nat) ≤ mass 5 .labor q.board out + (r.extra-delta)) :
    (sumConsumes r.tg (root r c w a delta).p (root r c w a delta).l ms : Int) ≤
      (root r c w a delta).doomed := by
  have a := pl.labor_budget (initial_valid _) turn r.tg
  rw [labor_zero,labor_final named] at a
  dsimp only [root] at a ⊢
  omega

end Chess.Cpp
