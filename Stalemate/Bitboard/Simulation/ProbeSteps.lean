import Stalemate.Bitboard.Simulation.ProbeBase
namespace BitSearch.Correct.Physical
open BitSearch.Fast Chess.Groups
set_option maxHeartbeats 500000
set_option maxRecDepth 20000
theorem walk_flat (f : Nat → Array Move → Array Move) (x : U) (start : Array Move)
    (g : Nat → List Move) (e : ∀ i out, (f i out).toList=out.toList ++ g i) :
    (walk f 64 x start).toList = start.toList ++ bits.flatMap fun i =>
      if bit x (Chess.Cpp.index i) then g (Chess.Cpp.index i) else [] := by
  rw [walk_list,←enum,List.filter_map,List.foldl_map]
  induction bits generalizing start with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons,List.flatMap_cons,Function.comp_apply]
    by_cases hit : bit x (Chess.Cpp.index a)=true <;>
      simp only [hit,Bool.false_eq_true,if_false,if_true,List.foldl_cons,ih,e,List.append_assoc,
        List.nil_append]

theorem emitted (b : Board) (g : Geo) (c a t : Nat) (out : Array Move) :
    (emitTarget b g (occupancy b c) (b.who a) (b.kind (b.who a)) a t out).toList =
      out.toList ++ (if unobstructed b g c a t then prints b a t else []) := by
  unfold emitTarget
  simp only [unobstructed,prints,ascends,bne]
  cases free : g.between[a*64+t]! &&& occupancy b c == 0 with
  | false => simp
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,if_false,if_true]
    split <;> simp [emitFour,regularMove,regCap]

def launch (b : Board) (g : Geo) (c : Nat) (dst : U) :=
  emitSource b g c (occupancy b c) (b.ours (1-c) ||| b.epBit) (dst &&& (~~~(b.ours c ||| b.ki)))

#print axioms emitted
end BitSearch.Correct.Physical
