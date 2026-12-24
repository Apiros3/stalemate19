import Stalemate.Search.Reference.SearchCriterion

namespace Chess.Cpp
open Ledger Kind

def wallCheck (r : Config) (f : Surface) (p : Pos) (w : Nat) : Bool :=
  squares.all fun s => !f.wall s ||
    decide (s ∈ origins ∧ ((s.2=1 ∧ r.tg s=some ⟨s,pawn⟩) ∨
      (s.2=0 ∧ s≠(4,0) ∧ s≠corner white false ∧ s≠corner white true ∧
       (r.tg s).map Target.square=some s ∧
       w < need (omitOne r.tg s) p birth r.castle + 2)))

variable {r : Config} {f : Surface} {p q : Pos} {w : Nat} {l : Labels}
    {c : Side} {ms : List Move}

theorem wall_sound (chk : wallCheck r f p w=true) :
    WallRule f r.tg p r.castle w := by
  intro s hs wall
  have ok := List.all_eq_true.mp chk s hs
  simp only [wall,Bool.not_true,Bool.false_or,decide_eq_true_eq] at ok
  refine ⟨ok.1,?_⟩
  rcases ok.2 with pawnCase|⟨rank,kingNe,left,right,home,budget⟩
  · exact .inl pawnCase
  · refine .inr ⟨rank,kingNe,fun sh => by cases sh <;> assumption,?_,budget⟩
    cases h : r.tg s with
    | none => simp [h] at home
    | some u =>
      rcases u with ⟨x,k⟩
      simp [h] at home
      exact ⟨k,by rw [home]⟩

/-- At most the unused part of the actual survivor budget can be needed
    by any lost man. This is a useful weaker interface to deaths.h. -/
def lostRoom (w : Nat) (q : Pos) (l : Labels) :=
  w - (mass 5 .labor q.board l).toNat

structure Supplied (r : Config) (p : Pos) (w : Nat) (q : Pos) (l : Labels) where
  f : Surface
  d : Deaths.Table
  prices : Bids
  checked : audit r f prices=true
  walls : wallCheck r f p w=true
  mode : d.mode=r.castle
  geom : Deaths.Geometry d
  homes : Deaths.HomeRule d r.tg (Deaths.actualExtra d.mode r.tg l)
  writes : Deaths.Writes f r.tg d (lostRoom w q l)

def Supplied.data (a : Supplied r {start with turn:=c} w q l)
    (pl : Plans r.castle {start with turn:=c} birth ms q l)
    (fit : Fits r q l) (lim : w ≤ 9) : DataOK r {start with turn:=c} w q l := by
  rw [← a.mode] at pl
  refine ⟨a.f,a.d,Deaths.actualExtra a.d.mode r.tg l,lostRoom w q l,fromAudit a.checked,
    wall_sound a.walls,a.mode,a.geom,Deaths.chosen_home pl fit.ends a.geom a.homes,
    Deaths.actual_departed _ _ _ _,a.writes,?_,?_⟩
  · rw [Deaths.leftOver,labor_final fit.named]
    unfold lostRoom; omega
  · unfold lostRoom; omega

#print axioms Supplied.data
end Chess.Cpp
