import Stalemate.Bitboard.Moves.ProbeUpdate
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x y : Frame} {n : Node} {v : Victim} {ex sp : Nat}
  {k : Kind} {cfg : Config} {t : Chess.Move} {m : BitSearch.Move}

def works (cfg : Config) (b : BitSearch.Board) (q sp : Nat) (p : Bool) (i : Nat) :=
  b.pos i != 64 && testSq cfg b q sp p i

theorem walkReach (cfg : Config) (b : BitSearch.Board) (q sp : Nat) (p : Bool) :
    reachable cfg b q sp p =
      ((List.range 64).filter (bit cfg.missing)).any (works cfg b q sp p) := by
  let f := works cfg b q sp p
  have loop (n : Nat) (u : U) (a : Bool) :
      walk (fun i z => z || f i) n u a = (a || reachSome cfg b q sp p n u) := by
    induction n generalizing a u with
    | zero => simp [reachSome,walk_zero]
    | succ n ih =>
      rw [walk_succ,reachSome]
      by_cases zero : (u==0)=true
      · simp [zero]
      rw [if_neg zero,if_neg zero,ih]
      simp only [byte_eq]
      change _ = (a || (if f (lsb u) then true else reachSome cfg b q sp p n (eraseLow u)))
      cases f (lsb u) <;> simp
  have fold (l : List Nat) (a : Bool) :
      l.foldl (fun z i => z || f i) a = (a || l.any f) := by
    induction l generalizing a with
    | nil => simp
    | cons i l ih => simp only [List.foldl_cons,ih,List.any_cons,Bool.or_assoc]
  have h := loop 64 cfg.missing false
  rw [walk_list,fold,reach64,Bool.false_or,Bool.false_or] at h
  exact h.symm

theorem masks_walk (cfg : Config) (b : BitSearch.Board) (sp : Nat) (p : Bool) (req : U) :
    Fast.masks cfg b sp p req = walk (stepMask cfg b sp p) 64 req 0 := by
  have one (q : Nat) (v : U) :
      (pure (.yield (stepMask cfg b sp p q v)) : Id (ForInStep U)) =
      (if !reachable cfg b q sp p then pure (.yield (v ||| sq q)) else pure (.yield v)) := by
    unfold stepMask
    cases reachable cfg b q sp p <;> rfl
  simp only [walk,Fast.masks,Id.run,pure_bind,bind_pure,one]
  rfl

theorem masks_at (cfg : Config) (b : BitSearch.Board) (sp : Nat) (p : Bool) (req : U)
    (i : Nat) (hi : i<64) :
    bit (Fast.masks cfg b sp p req) i = (bit req i && !reachable cfg b i sp p) := by
  have step (l : List Nat) (z : U) (small : ∀ j ∈ l, j<64) :
      bit (l.foldl (fun a j => stepMask cfg b sp p j a) z) i=true ↔
      bit z i=true ∨ (i∈l ∧ reachable cfg b i sp p=false) := by
    induction l generalizing z with
    | nil => simp
    | cons j l ih =>
      rw [List.foldl_cons,ih _ (fun k hk => small k (List.mem_cons_of_mem _ hk))]
      rw [stepMask,List.mem_cons]
      cases eq : reachable cfg b j sp p
      · simp only [Bool.false_eq_true, if_false,bit_or,bit_sq (small j (by simp)),
          Bool.or_eq_true,decide_eq_true_eq]
        by_cases same : j=i
        · subst j; simp [eq]
        · simp [same,Ne.symm same]
      · by_cases same : j=i
        · subst j; simp [eq]
        · simp [Ne.symm same]
  rw [masks_walk,walk_list]
  apply Bool.eq_iff_iff.mpr
  rw [step _ _ (fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1)]
  simp [bit_z,hi]

#print axioms masks_at
end BitSearch.Correct.Physical
