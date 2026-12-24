import Stalemate.Bitboard.Refinement.StepTransfer
import Stalemate.Bitboard.Refinement.MoveGate
import Stalemate.Bitboard.Refinement.CastleFusion

/-! The only invariant of recursive calls used to compare the two searches
    is a collection of board fields. Reachability is defined using one
    original move at a time. It does not refer to either search result. -/
namespace BitSearch.Fast
open BitSearch.Correct

def castleFlag (b : Board) (c j : Nat) :=
  b.flags &&& (if c==0 then (if j==0 then 1 else 2) else (if j==0 then 4 else 8)) == 0
def castleSafe (b : Board) (g : Geo) (c j : Nat) :=
  g.between[b.pos (kingId c)*64+b.pos (rookId c j)]! &&&
    (b.ours c ||| b.ours (1-c)) == 0 &&
    !b.check g c && !b.attacked g ((b.pos (kingId c)+kingEnd b c j)/2) c
def longMove (b : Board) (c j : Nat) : Move := ⟨kingId c,kingEnd b c j,32,6,rookId c j⟩

inductive Issued (g : Geo) (b : Board) (c : Nat) : Move → Prop
  | normal (a t p : Nat) (ha : a<64) (ht : t<64)
      (own : bit (b.ours c) a=true) (free : bit (b.ours c) t=false)
      (king : bit b.ki t=false)
      (possible : bit (candid b g c (b.ours c ||| b.ours (1-c)) (b.ours (1-c) ||| b.epBit) a) t=true)
      (clear : ¬(g.between[a*64+t]! &&& (b.ours c ||| b.ours (1-c)) != 0)=true)
      (promotion : if b.kind (b.who a)==5 && (t<8 || t≥56) then p ∈ [3,0,2,1] else p=6) :
      Issued g b c ⟨b.who a,t,regCap b a t,p,32⟩
  | fortify (j : Nat) (side : j=0 ∨ j=1) (allowed : castleFlag b c j=false)
      (safe : castleSafe b g c j=true) : Issued g b c (longMove b c j)

def nextPay (r : Config) (c : Nat) (m : Move) := if c==0 then payment r m else 0

structure BoardFields (r : Config) (b : Board) (c : Nat) : Prop where
  proper : Proper r b
  source : ∀ a, a<64 → bit (b.ours c) a=true → b.pos (b.who a)=a
  ep : b.ep<64 → bit b.w b.ep=false
  king : b.kind (kingId c)=4
  cast : ∀ j, j=0 ∨ j=1 → castleFlag b c j=false → castleSafe b r.g c j=true →
    kingEnd b c j<64 ∧ (c=1 → bit b.w (kingEnd b c j)=false)
  applied : ∀ m, Issued r.g b c m → Effects r b c m

inductive Reached (opt : Run) (x : Frame) : Frame → Prop
  | start : Reached opt x x
  | next {u y : Frame} {m : Move} {ex sp : Nat} (prev : Reached opt x u)
      (issued : Issued opt.r.g u.b u.c m) (ok : attempt opt u ex sp m = some y) :
      Reached opt x y

theorem turn_next {opt : Run} {x y : Frame} {m : Move} {ex sp : Nat}
    (ok : attempt opt x ex sp m = some y) :
    y.c = 1-x.c ∧ y.w=x.w-(1-x.c) ∧ y.a=x.a-x.c ∧ y.depth=x.depth+1 := by
  let P := fun z : Option Frame => ∀ u, z=some u →
    u.c = 1-x.c ∧ u.w=x.w-(1-x.c) ∧ u.a=x.a-x.c ∧ u.depth=x.depth+1
  have e : P (attempt opt x ex sp m) := by
    rw [attempt,choose_natural opt x ex sp m none some P]
    have yes (u : Board) (p : Bool) (d t : Int) :
        P (some ⟨u,1-x.c,x.w-(1-x.c),x.a-x.c,x.depth+1,p,d,t⟩) = True := by simp [P]
    have no : P none = True := by simp [P]
    cases x
    simp only at yes
    simp only [choose,Id.run,Id.bind_eq,Id.pure_eq,yes,no,ite_self]
  exact e y ok
#print axioms turn_next
end BitSearch.Fast
