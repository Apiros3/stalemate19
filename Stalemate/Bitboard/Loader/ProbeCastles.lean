import Stalemate.Constructive.Range
import Stalemate.Bitboard.Simulation.ProbePre

namespace BitSearch.Correct.Physical
open BitSearch.Fast
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

def appendCastles (b : Board) (g : Geo) (c : Nat) (src dst : U) (input : Array Move) : Array Move := Id.run do
  let own := b.ours c
  let opp := b.ours (1-c)
  let occ := own ||| opp
  let mut out := input
  if b.flags &&& (3 <<< (2*c)) != 0 && src &&& own &&& b.ki != 0 then
    let king := 4+16*c
    let fromSq := b.pos king
    for j in [:2] do
      if b.flags &&& (1 <<< (j+2*c)) == 0 then continue
      let rook := 7*j+16*c
      let t := if j==0 then fromSq-2 else fromSq+2
      if dst &&& sq t != 0 && g.between[fromSq*64+b.pos rook]! &&& occ == 0 &&
         !b.check g c && !b.attacked g ((fromSq+t)/2) c then
        out := out.push ⟨king,t,32,6,rook⟩
  return out

def castleGate (b : Board) (c : Nat) (src : U) :=
  b.flags &&& (3 <<< (2*c)) != 0 && src &&& b.ours c &&& b.ki != 0

def castleOff (b : Board) (c j : Nat) := b.flags &&& (1 <<< (j+2*c)) == 0

def castleLand (b : Board) (g : Geo) (c : Nat) (dst : U) (j : Nat) :=
  dst &&& sq (kingEnd b c j) != 0 &&
  g.between[b.pos (kingId c)*64+b.pos (rookId c j)]! &&& (b.ours c ||| b.ours (1-c)) == 0 &&
  !b.check g c && !b.attacked g ((b.pos (kingId c)+kingEnd b c j)/2) c

def castleIssued (b : Board) (g : Geo) (c : Nat) (src dst : U) (j : Nat) :=
  castleGate b c src && !castleOff b c j && castleLand b g c dst j

def castleSide (b : Board) (g : Geo) (c : Nat) (src dst : U) (j : Nat) :=
  if castleIssued b g c src dst j then [longMove b c j] else []

def castleMoves (b : Board) (g : Geo) (c : Nat) (src dst : U) :=
  castleSide b g c src dst 0 ++ castleSide b g c src dst 1

private def stepCastle (b : Board) (g : Geo) (c : Nat) (dst : U) (j : Nat) (out : Array Move) :=
  if castleOff b c j then out else
    if castleLand b g c dst j then out.push (longMove b c j) else out

private theorem unroll (b : Board) (g : Geo) (c : Nat) (src dst : U) (input : Array Move) :
    appendCastles b g c src dst input =
    if castleGate b c src then stepCastle b g c dst 1 (stepCastle b g c dst 0 input) else input := by
  simp only [appendCastles,Id.bind_eq,Id.pure_eq,Id.run,Std.Range.finite_forIn_eq_forIn_range',show List.range' 0 ([:2] : Std.Range).size 1=[0,1] from rfl,List.forIn_cons,List.forIn_nil]
  have lift (test : Prop) [Decidable test] (a b : Array Move) :
      (if test then ForInStep.yield a else ForInStep.yield b) = ForInStep.yield (if test then a else b) :=
    (apply_ite ForInStep.yield test a b).symm
  simp only [lift]
  rfl

theorem appendCastles_list (b : Board) (g : Geo) (c : Nat) (src dst : U) (input : Array Move) :
    (appendCastles b g c src dst input).toList=input.toList ++ castleMoves b g c src dst := by
  rw [unroll]
  cases gate : castleGate b c src
  · simp [castleMoves,castleSide,castleIssued,gate]
  · have step (j : Nat) (a : Array Move) :
        (stepCastle b g c dst j a).toList=a.toList ++ castleSide b g c src dst j := by
      cases off : castleOff b c j <;> cases on : castleLand b g c dst j <;>
        simp [stepCastle,castleSide,castleIssued,gate,off,on]
    simp only [if_true,step,castleMoves,List.append_assoc]

theorem castle_isIssued {b : Board} {g : Geo} {c j : Nat} {src dst : U}
    (side : c=0 ∨ c=1) (hj : j=0 ∨ j=1) (h : castleIssued b g c src dst j=true) :
    Issued g b c (longMove b c j) := by
  have ⟨⟨_,off⟩,on⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
  refine .fortify j hj ?_ ?_
  · have e : castleFlag b c j=castleOff b c j := by
      rcases side with rfl|rfl <;> rcases hj with rfl|rfl <;> rfl
    exact e.trans (by simpa using off)
  · simp only [castleLand,Bool.and_eq_true] at on
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨on.1.1.2,on.1.2⟩,on.2⟩

theorem castleMoves_issued {b : Board} {g : Geo} {c : Nat} {src dst : U} {m : Move}
    (side : c=0 ∨ c=1) (mem : m∈castleMoves b g c src dst) : Issued g b c m := by
  have single (j : Nat) (hj : j=0 ∨ j=1) (h : m∈castleSide b g c src dst j) : Issued g b c m := by
    unfold castleSide at h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      exact castle_isIssued side hj (by assumption)
    · contradiction
  exact (List.mem_append.mp mem).elim (single 0 (.inl rfl)) (single 1 (.inr rfl))

end BitSearch.Correct.Physical
