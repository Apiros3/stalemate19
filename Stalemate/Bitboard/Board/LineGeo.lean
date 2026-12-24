import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Board.LineMasks
/-! Static geometry observations needed to preserve the board.  Only
    intermediate squares for castling and double pawn moves are used. -/
namespace BitSearch.Fast.Site
set_option maxHeartbeats 650000
def homeK (c : Nat) := 4+56*c
def homeR (c j : Nat) := 7*j+56*c
def endK (c j : Nat) := if j==0 then homeK c-2 else homeK c+2

def grid (g : Geo) : Bool :=
  [0,1].all fun c =>
    [0,1].all (fun j =>
      let z := g.between[homeK c*64+homeR c j]!
      bit z (endK c j) && bit z (rookTo (endK c j))) &&
    (List.range 64).all fun a =>
      [a+16,a-16].all fun t =>
        if (t<64 ∧ (a+16=t ∨ t+16=a)) ∧
           (bit g.go[(5+c)*64+a]! t=true ∨ bit g.take[c*64+a]! t=true) then
          decide (((a+t)/2) ^^^ 8 = t) && bit g.between[a*64+t]! ((a+t)/2)
        else true

variable {g : Geo} {b : Board} {c j a t : Nat}

theorem castle_grid (ok : grid g=true) (hc : c=0 ∨ c=1) (hj : j=0 ∨ j=1) :
    bit g.between[homeK c*64+homeR c j]! (endK c j)=true ∧
    bit g.between[homeK c*64+homeR c j]! (rookTo (endK c j))=true := by
  have e := List.all_eq_true.mp ok c (by simpa using hc)
  exact Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp e).1 j (by simpa using hj))

theorem ep_grid (ok : grid g=true) (hc : c=0 ∨ c=1) (ha : a<64) (ht : t<64)
    (pawn : b.kind (b.who a)=5)
    (cand : bit (candid b g c (b.ours c ||| b.ours (1-c)) (b.ours (1-c) ||| b.epBit) a) t=true)
    (step : a+16=t ∨ t+16=a) :
    ((a+t)/2) ^^^ 8=t ∧ bit g.between[a*64+t]! ((a+t)/2)=true := by
  have e := List.all_eq_true.mp ok c (by simpa using hc)
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp e).2 a (List.mem_range.mpr ha)
  have cell := List.all_eq_true.mp row t (by simp;arith)
  have possible : bit g.go[(5+c)*64+a]! t=true ∨ bit g.take[c*64+a]! t=true := by
    simp only [candid,pawn,beq_self_eq_true,if_true,bit_or,bit_and,
      Bool.and_eq_true,Bool.or_eq_true] at cand
    exact cand.imp And.left And.left
  rw [if_pos (And.intro (And.intro ht step) possible),Bool.and_eq_true,
    decide_eq_true_eq] at cell
  exact cell

def openLine (b : Board) (g : Geo) (c a t : Nat) :=
  g.between[a*64+t]! &&& (b.ours c ||| b.ours (1-c)) = 0

theorem Marked.clear (h : Marked b) (hc : c=0 ∨ c=1)
    (empty : openLine b g c a t) {s : Nat} (hs : s<64)
    (interior : bit g.between[a*64+t]! s=true) : b.who s=32 := by
  have no := congrArg (fun w => bit w s) empty
  have lim : b.who s≤32 := h.ok.exactEmpty s hs
  rcases hc with rfl|rfl <;>
    simp [bit_and,bit_or,interior,bit_z,Board.ours,h.white s hs,h.black s hs,light,dark] at no <;>
    arith

theorem castle_bounds (hc : c=0 ∨ c=1) (hj : j=0 ∨ j=1) :
    kingId c<32 ∧ (kingId c<16 ↔ c=0) ∧ homeK c<64 ∧ rookId c j<32 ∧ homeR c j<64 ∧
    endK c j<64 ∧ rookTo (endK c j)<64 ∧ rookTo (endK c j)≠endK c j :=
  by rcases hc with rfl|rfl <;> rcases hj with rfl|rfl <;> decide

#print axioms ep_grid
#print axioms castle_grid
end BitSearch.Fast.Site
