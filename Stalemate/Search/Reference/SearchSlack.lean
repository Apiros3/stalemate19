import Stalemate.Search.Reference.SearchBank
namespace Chess.Cpp
open Kind Ledger Groups

def wealth (r : Config) : Rate :=
  fun s u _ => if u.1=black then (r.pot.val u.2 s : Int) else 0
def bank (r : Config) (p : Pos) (l : Labels) := stock (wealth r) p.board l

/-- On a capture by a White pawn designated to survive as a pawn, credit
    remains available for an offering obligation even after the man disappears. -/
def saved (r : Config) (p : Pos) (l : Labels) (k : Kind) (m : Move) : Int :=
  if p.turn && keep r.tg l m.src then
    unit (wealth r) (victim p k m) (p.board (victim p k m)) (l (victim p k m))
  else 0

def offersValue (r : Config) : Pos → Labels → List Move → Int
  | _,_,[] => 0
  | p,l,m::ms =>
    let k := asKind p m.src
    saved r p l k m + offersValue r (after p k m) (record 5 p l k m) ms

/-- Resource balance. The two coefficients below are A+D*F=5 and D*F=4.
    A capture refunds four, but deducts twice the victim's actual move count. -/
def balance (r : Config) (n : Node) : Int :=
  bank r n.p n.l + 5*(n.a:Int) + 4*mass 5 .losses n.p.board n.l +
    2*((n.w:Int)+mass 5 .labor n.p.board n.l)

variable {r : Config} {n : Node} {k : Kind} {m : Move}
  {p q : Pos} {l out : Labels} {ms : List Move}

theorem credit_change (ok : allowed n.p k m=true) (r : Config) :
    bank r (after n.p k m) (record 5 n.p n.l k m) =
    bank r n.p n.l + (if n.p.turn then -(discarded r n k m:Int)
                       else forward r.pot.val n.p k m) - saved r n.p n.l k m := by
  unfold bank
  rw [stock_change _ ok]
  rcases enemy_only ok with h|⟨z,h⟩ <;>
    cases side : n.p.turn <;>
    simp [side,h,discarded,wealth,forward,saved,rookGain,unit,black] <;>
    (try split) <;> omega

theorem clock_change (ok : allowed n.p k m=true) (tim : timeLeft n=true) (r : Config) :
    let t := advance r n k m
    5*(t.a:Int) + 4*mass 5 .losses t.p.board t.l + 2*((t.w:Int)+mass 5 .labor t.p.board t.l) =
    5*(n.a:Int) + 4*mass 5 .losses n.p.board n.l + 2*((n.w:Int)+mass 5 .labor n.p.board n.l)
      - (if n.p.turn then 0 else 1+2*(pay n k m:Int)) := by
  intro t
  simp only [t,advance]
  rw [master_change 5 .losses n.l ok,master_change 5 .labor n.l ok]
  rcases enemy_only ok with h|⟨z,h⟩ <;> cases side : n.p.turn <;>
    simp [side,h,value,Label.add,pay,timeLeft] at tim ⊢ <;> omega

theorem balance_step (ok : allowed n.p k m=true) (tim : timeLeft n=true) (r : Config) :
    balance r (advance r n k m) =
      balance r n + change r n k m - saved r n.p n.l k m := by
  have h := clock_change ok tim r
  have a : bank r (advance r n k m).p (advance r n k m).l = _ := credit_change ok r
  dsimp only at h
  simp only [balance,change,a]
  cases side : n.p.turn <;> simp only [side,if_true,Bool.false_eq_true,if_false] at h ⊢ <;> omega

/-- A task must be serviced by a distinct unit of credit. Entries may be
    unused. The assignment need not minimize the transportation cost. -/
inductive Assign : List Nat → List Nat → Prop
  | nil {supply} : Assign [] supply
  | use {d ds u us rest} (available : us.Perm (u::rest))
      (price : d ≤ u) (others : Assign ds rest) : Assign (d::ds) us

private theorem sum_nat {xs ys : List Nat} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem Assign.funded {xs ys : List Nat} (h : Assign xs ys) : xs.sum ≤ ys.sum := by
  induction h with
  | nil => simp
  | use perm p _ ih => rw [sum_nat perm,List.sum_cons,List.sum_cons]; omega

/-- The numerical premise supplied by the matching prices, before any
    prefix pruning. It mentions only initial credit, final credit and offers. -/
structure Priced (r : Config) (p : Pos) (l : Labels) (ms : List Move)
    (q : Pos) (out : Labels) : Prop where
  funding : ∃ prices supply : List Nat,
    r.pot.base + bank r p l ≤ (prices.sum:Int) ∧
    (supply.sum:Int) ≤ bank r q out + offersValue r p l ms ∧ Assign prices supply

def requiredEnd (r : Config) (q : Pos) (out : Labels) :=
  bank r q out + 4*mass 5 .losses q.board out + 2*mass 5 .labor q.board out

def Solvent (r : Config) (n : Node) (ms : List Move) (q : Pos) (out : Labels) :=
  balance r n - n.slack ≤ requiredEnd r q out + offersValue r n.p n.l ms

theorem Solvent.step (ok : allowed n.p k m=true) (tim : timeLeft n=true)
    (h : Solvent r n (m::ms) q out) : Solvent r (advance r n k m) ms q out := by
  unfold Solvent at *
  rw [offersValue,mover ok] at h
  rw [balance_step ok tim]
  simp only [advance] at *
  omega

theorem Solvent.last (h : Solvent r n [] n.p n.l) : 0 ≤ n.slack := by
  unfold Solvent at h
  simp only [balance,requiredEnd,offersValue] at h
  omega

def deaths (r : Config) := (origins.filter fun i => (r.tg i).isNone).length

theorem solvent_root {c : Side} {w a delta : Nat}
    (cash : Priced r {start with turn:=c} birth ms q out)
    (size : (live q).length + deaths r = 16)
    (labor : (w-delta:Nat) ≤ mass 5 .labor q.board out + (r.extra - delta)) :
    Solvent r (root r c w a delta) ms q out := by
  obtain ⟨ds,us,price,supply,asg⟩ := cash.funding
  have full := asg.funded
  have loss : mass 5 .losses start.board birth = -16 := initial_mass 5 (by decide) .losses
  have work : mass 5 .labor start.board birth = 0 := initial_mass 5 (by decide) .labor
  unfold deaths at size
  dsimp only at price supply
  simp only [Solvent,balance,requiredEnd,root,loss,work,live_mass q]
  omega

end Chess.Cpp
