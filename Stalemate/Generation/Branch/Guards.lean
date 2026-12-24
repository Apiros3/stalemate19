import Stalemate.Generation.Branch.BranchState
import Stalemate.Bounds.Ledger.DetourCost

/-! Necessary inequalities at a partial assignment, measured in plies. Signed subtraction is essential at a leaf. -/
namespace Chess.Branch
open Ledger Endpoint Kind
noncomputable section

variable {q : Pos} {l : Labels} {roof W B : Nat} {cs : Option Bool} {n : Node q}

def canMove (n : Node q) : Int := min n.active.length (n.spare : Int)
def need (n : Node q) := count n.view.Required
def compulsory (n : Node q) (roof : Nat) : Int :=
  max 0 (count (fronts n.view roof) - count (joint n.view roof) - (canMove n - need n))
def home (n : Node q) : Int := (n.lost : Int) + n.active.length - n.spare

structure Pass (n : Node q) (roof B : Nat) (add : Int) : Prop where
  first : (n.lost : Int) + n.active.length - canMove n < (B:Int)
  required : need n ≤ canMove n
  supply : max 0 (home n) + n.offers + compulsory n roof ≤ (B:Int)
  spare : add ≤ n.spare
  leaf : n.active=[] ∨ n.spare=0 →
    home n + add + n.offers + count (fronts n.view roof) + saving roof .combined ≤ (B:Int)

theorem cuts (b : Bounds roof q.board l W B) (sh : Shared cs q l)
    (long : Detour cs q l) (rookD : RookDetour cs q l)
    (h : Terminal q) (hi : roof ≤ 5) (cheap : Cheap n.view roof l)
    (f : Faithful n l cs officerDistance W) :
    Pass n roof B (extra n.view l cs) := by
  have lab := b.limit .labor
  have lost := b.limit .losses
  have arr := b.limit .arrivals
  have both := b.limit .combined
  rw [combined_sum,loss_sum] at both
  rw [loss_sum] at lost
  simp only [initial,budget,saving,Int.zero_add] at lab lost arr both
  have ac := f.unseen_bound b.valid
  have spend := detour_bound b.valid sh long rookD f.rest
  have offer := offered_bound b.valid hi cheap
  rw [f.gifts] at offer
  have books := f.books
  have price := f.price
  have live := tally_live n.view
  have req := tally_required n.view h
  have union := tally_fronts n.view roof h
  have nf := nonneg_count (unseen n.view)
  have nb := nonneg_count (blockers (q:=q) roof)
  have nx : 0 ≤ extra n.view l cs := by unfold extra; split <;> decide
  have sav : 0 ≤ (if roof ≤ 3 then (1:Int) else 0) := by split <;> decide
  have uc : count (unseen n.view) ≤ canMove n := by unfold canMove; omega
  have bc : compulsory n roof ≤ count (blockers (q:=q) roof) := by
    unfold compulsory need; omega
  have cover : home n + extra n.view l cs + n.offers + count (blockers (q:=q) roof)
      + saving roof .combined ≤ (B:Int) := by
    unfold home; simp only [saving]; omega
  refine ⟨by omega,by unfold need; omega,?_,by omega,?_⟩
  · simp only [saving] at cover; omega
  · intro leaf
    have none : count (unseen n.view) = 0 := by
      rcases leaf with empty|zero
      · rw [empty,List.length_nil] at ac; omega
      · omega
    have direct : count (fronts n.view roof) ≤ count (blockers (q:=q) roof) := by
      have sub : count (joint n.view roof) ≤ count n.view.Required := by
        apply mono_total
        intro s _
        by_cases e : n.view.Required s
        · simp [flag,joint,e]; split <;> decide
        · simp [flag,joint,e]
      omega
    omega

#print axioms cuts
end
end Chess.Branch
