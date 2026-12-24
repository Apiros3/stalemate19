import Stalemate.Bitboard.Moves.ProbeSource
import Stalemate.Bitboard.Simulation.ProbePre
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x y : Frame} {n : Node} {v : Victim} {ex sp : Nat}
  {k : Kind} {cfg : Config} {t : Chess.Move} {m : BitSearch.Move}


private def flagA : BitSearch.Acc := ⟨0,0,#[]⟩
private def flagB : BitSearch.Acc := ⟨1,0,#[]⟩
private def flagStep : Recurse := fun _ _ _ _ _ _ _ _ => flagB

def authorise (cfg : Config) (x : Frame) (ex sp : Nat) (m : BitSearch.Move) :=
  if x.c=0 then permit cfg x.b x.pending m ex sp
  else !(decide (m.cap<32) && cfg.tar[m.cap]! != 64)

theorem attempt_view (side : x.c=0 ∨ x.c=1) :
    (attempt ⟨cfg,false,0⟩ x ex sp m).isSome =
    (authorise cfg x ex sp m && decide (0≤slope cfg x m) &&
      !(x.b.make m (nextPay cfg x.c m)).check cfg.g x.c) := by
  let flag := fun (y : Option Frame) => if y.isSome then flagB else flagA
  have test (o : Option Frame) : o.isSome = ((flag o).status==1) := by cases o <;> rfl
  rw [test,attempt,choose_natural _ _ _ _ _ none some flag]
  change ((compared flagStep ⟨cfg,false,0⟩ x ex sp m flagA).status==1)=_
  rcases side with c|c
  · rw [compared_white _ _ _ _ _ _ _ c]
    simp only [authorise,slope,nextPay,c,finalW,if_true,beq_self_eq_true]
    by_cases a : permit cfg x.b x.pending m ex sp=true
    · by_cases p : nextW cfg x.b m x.slack<0
      · simp [a,p,Int.not_le.mpr p,flagA]
      · cases h : (x.b.make m (Fast.payment cfg m)).check cfg.g 0 <;>
          simp [a,p,Int.not_lt.mp p,h,flagA,flagB,canonical,flagStep]
    · simp [Bool.eq_false_iff.mpr a,flagA]
  · rw [compared_black _ _ _ _ _ _ _ c]
    simp only [authorise,slope,nextPay,c,show (1==0)=false by decide,
      show (1:Nat)≠0 by decide,if_false,Bool.false_eq_true]
    cases a : (decide (m.cap<32) && cfg.tar[m.cap]! != 64)
    · by_cases p : nextB cfg x.b m x.slack<0
      · simp [p,Int.not_le.mpr p,flagA]
      · cases h : (x.b.make m 0).check cfg.g 1 <;>
          simp [p,Int.not_lt.mp p,h,flagA,flagB,canonical,flagStep]
    · simp [flagA]

theorem black_guard (h : Aligned r x n v) (ok : allowed n.p k t=true)
    (eq : Matched n m k t) (bound : m.cap≤32)
    (rates : Rates cfg r.tg) (side : n.p.turn=false) :
    authorise cfg x ex sp m = stepOK r.tg n.p n.l n.pending ex sp k t := by
  rcases enemy_only ok with empty|⟨z,occ⟩
  · simp [authorise,h.color,side,stepOK,empty,takenEmpty eq bound empty]
  · rw [side] at occ
    obtain ⟨_,key,lt,_⟩ := takenFields h ok eq occ
    have mem := in_origins (q:=n.p) h.book.valid occ
    have tag := key.trans (num_white mem)
    apply Bool.eq_iff_iff.mpr
    simp only [authorise,h.color,side,stepOK,occ,lt,decide_true,Bool.true_and,tag]
    simp [absent_iff rates mem]
    omega

end BitSearch.Correct.Physical
