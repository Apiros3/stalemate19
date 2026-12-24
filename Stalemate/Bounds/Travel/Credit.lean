import Stalemate.Bounds.Travel.Lost
import Stalemate.Bounds.Travel.BlackOpening
namespace Chess.Routes
open Kind Ledger Reconstruct

def score (v : Potential) (s : Sq) (u : Option Man) : Int :=
  match u with
  | some (false,z) => v z s
  | _ => 0

def bank (v : Potential) (b : Board) : Int := total (fun s => score v s (b s))

theorem pos (v : Potential) (a : Sq) (u : Option Man) : 0 ≤ score v a u := by
  unfold score; split <;> omega

theorem erase_le (v : Potential) (b : Board) {s : Sq} (_hs : s ∈ squares) :
    bank v (fun a => if a=s then none else b a) ≤ bank v b := by
  apply mono_total; intro a _
  dsimp only; split
  · exact pos v a (b a)
  · exact Int.le_refl _

theorem shift_le (v : Potential) (b : Board) (u : Man) {s t : Sq}
    (hs : s ∈ squares) (ht : t ∈ squares) (_ne : s≠t) :
    bank v (shift b s t u) ≤ bank v b - score v s (b s) + score v t (some u) := by
  let b' : Board := fun a => if a=s then none else b a
  have drop : bank v b' = bank v b - score v s (b s) + score v s (b' s) :=
    replace_sum (f:=fun a => score v a (b a)) (g:=fun a => score v a (b' a))
      squares_once hs (by intro a d; simp [b',d])
  have gain : bank v (shift b s t u) =
      bank v b' - score v t (b' t) + score v t (shift b s t u t) :=
    replace_sum (f:=fun a => score v a (b' a)) (g:=fun a => score v a (shift b s t u a))
      squares_once ht (by intro a d; simp only [b',shift,if_neg d])
  have h0 : score v s (b' s) = 0 := by simp [b',score]
  have h1 : shift b s t u t = some u := by simp [shift]
  rw [gain,h1,drop,h0]; have := pos v t (b' t); omega

variable {p q : Pos} {l out : Labels} {k : Kind} {m : Move}
  {v : Potential} {f : Sq → Nat} {ms : List Move} {d a : Nat}

def RookFree (v : Potential) : Prop :=
  ∀ sh, v rook (transit black sh) ≤ v rook (corner black sh)

theorem rook_ok (check : rookFree v=true) : RookFree v :=
  fun sh => of_decide_eq_true (List.all_eq_true.mp check sh (by cases sh <;> simp))

theorem change_bank (ok : allowed p k m=true)
    (free : p.turn=black → isCastle k m=true →
        v rook (transit black (short m)) ≤ v rook (corner black (short m))) :
    bank v (after p k m).board ≤ bank v p.board -
      score v m.src (some (p.turn,k)) + score v m.dst (some (p.turn,bornKind p k m)) := by
  have h := ok
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at h
  have src := h.1.1.1.1.2
  have hs := (mem_squares _).mpr h.1.1.1.1.1.1
  have ht := (mem_squares _).mpr h.1.1.1.1.1.2
  have ne : m.src ≠ m.dst := by
    intro eq; have land := h.1.1.1.2; simp [canLand,←eq,src] at land
  let b := shift p.board m.src m.dst (p.turn,bornKind p k m)
  have main := shift_le v p.board (p.turn,bornKind p k m) hs ht ne
  rw [src] at main
  apply Int.le_trans _ main
  by_cases cs : isCastle k m=true
  · let s := corner p.turn (short m)
    let t := transit p.turn (short m)
    have validS : s ∈ squares := by unfold s; cases p.turn <;> cases short m <;> decide
    have validT : t ∈ squares := by unfold t; cases p.turn <;> cases short m <;> decide
    have st : s ≠ t := by unfold s t; cases short m <;> simp [corner,transit]
    obtain ⟨_,home,dst,placed,_⟩ := castle_info ok cs
    have fromR : b s = some (p.turn,rook) := by
      have x : s ≠ m.src := by rw [home]; unfold s; cases short m <;> simp [corner]
      have y : s ≠ m.dst := by rw [dst]; unfold s; cases short m <;> simp [corner]
      simp only [b,shift,if_neg x,if_neg y]; exact placed
    have r := shift_le v b (p.turn,rook) validS validT st
    rw [fromR] at r
    have delta : score v t (some (p.turn,rook)) ≤ score v s (some (p.turn,rook)) := by
      unfold s t; cases e : p.turn
      · exact Int.ofNat_le.mpr (free e cs)
      · exact Int.le_refl _
    simp only [after,cs,if_true]
    change bank v (shift b s t (p.turn,rook)) ≤ bank v b
    omega
  · simp only [after,if_neg cs]
    split
    · next ep => exact erase_le v b (ep_facts ok ep).2.2.2.1
    · exact Int.le_refl _

/-- A surviving White move counts positively. A lost White man supplies
    one unit of capture credit. Use signed arithmetic throughout. -/
def load (b : Board) (l : Labels) : Int :=
  mass 5 .labor b l + mass 5 .losses b l

def combined (v : Potential) (d : Nat) (b : Board) (l : Labels) : Int :=
  bank v b + (d:Int)*load b l

theorem white_change (ok : allowed p k m=true) (side : p.turn=white)
    (g : Valid 5 p.board l) (v : Potential) (d : Nat) :
    combined v d (after p k m).board (record 5 p l k m) ≤ combined v d p.board l + d := by
  have x := localBound g ok .labor
  have y := localBound g ok .losses
  have z := change_bank (v:=v) ok (by intro eq; simp [eq,white,black] at side)
  simp only [side,white,Ledger.tariff,if_true,score] at x y z
  have b : load (after p k m).board (record 5 p l k m) ≤ load p.board l + 1 := by
    unfold load; omega
  have lim := Int.mul_le_mul_of_nonneg_left b (Int.ofNat_nonneg d)
  rw [Int.mul_add,Int.mul_one] at lim
  unfold combined; omega

theorem black_change (ok : allowed p k m=true) (side : p.turn=black)
    (g : Valid 5 p.board l) (tail : Trace 5 (after p k m) (record 5 p l k m) ms q out)
    (fee : safeFee (signature q out) f a d=true)
    (priced : v (bornKind p k m) m.dst ≤ v k m.src + f m.dst ∧
     (isCastle k m=true → v rook (transit black (short m)) ≤ v rook (corner black (short m)))) :
    combined v d (after p k m).board (record 5 p l k m) ≤ combined v d p.board l + a + d := by
  have h := ok
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at h
  have ht := (mem_squares _).mpr h.1.1.1.1.1.2
  have maxCost : f m.dst ≤ a+d := by
    simp only [safeFee,Bool.and_eq_true] at fee
    exact of_decide_eq_true (List.all_eq_true.mp fee.1.1 m.dst ht)
  have b := change_bank (v:=v) ok (fun _ => priced.2)
  simp only [side,black,score] at b
  have step := priced.1
  have work : load (after p k m).board (record 5 p l k m) ≤ load p.board l ∨
      (f m.dst ≤ a ∧ load (after p k m).board (record 5 p l k m) ≤ load p.board l + 1) := by
    unfold load
    rw [master_change 5 .labor l ok,master_change 5 .losses l ok]
    rcases enemy_only ok with no | ⟨z,taken⟩
    · left; simp [value,no,side,black]
    · rw [side] at taken
      by_cases zero : (l (victim p k m)).paid=0
      · exact Or.inr ⟨fee_bound fee ok side g tail taken zero,
          by simp [value,side,black,taken,zero]; omega⟩
      · left; simp [value,side,black,taken]; omega
  unfold combined
  rcases work with small|⟨cheap,large⟩
  · have lim := Int.mul_le_mul_of_nonneg_left small (Int.ofNat_nonneg d); omega
  · have lim := Int.mul_le_mul_of_nonneg_left large (Int.ofNat_nonneg d)
    rw [Int.mul_add,Int.mul_one] at lim; omega
#print axioms black_change
end Chess.Routes
