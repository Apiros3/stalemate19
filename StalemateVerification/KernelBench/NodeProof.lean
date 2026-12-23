import FastChildren

/-! Split the kernel check of the same uncached search into one theorem
    per recursive call. Each frontier is independently recomputed in Lean,
    so the list, order and number of children cannot be guessed. -/
namespace Chess.Cpp.Fused
open Ledger Groups

def frontier (r : Config) (d : Nat) (n : Node) : Option (Nat × List Move) :=
  match inspect r n with
  | .reject => some ((if n.slack < 0 then 0 else 1),[])
  | .success => none
  | .branch ex sp t => some (1,if d=0 then [] else children r n ex sp t)

variable {r : Config} {n : Node} {d k c h : Nat} {xs : List Move} {m : Move}

theorem empty (f : Move → Answer) : visit f [] = ⟨false,0⟩ := rfl

theorem plus {f : Move → Answer} (first : f m = ⟨false,h⟩)
    (rest : visit f xs = ⟨false,c⟩) : visit f (m::xs) = ⟨false,h+c⟩ := by
  rw [visit,first]; simp only [Bool.false_eq_true,if_false,rest]

theorem step (checked : frontier r d n=some (k,xs))
    (rest : visit (fun m => solve r (d-1) (child r n m)) xs = ⟨false,c⟩) :
    solve r d n = ⟨false,k+c⟩ := by
  rw [solve.eq_1]
  unfold frontier at checked
  cases i : inspect r n with
  | success => rw [i] at checked; contradiction
  | reject =>
    rw [i] at checked
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj checked)
    simp [visit] at rest
    rw [←rest]; rfl
  | branch ex sp t =>
    rw [i] at checked
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj checked)
    cases d with
    | zero => simp [visit] at rest; rw [←rest]
    | succ fuel =>
      simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one] at rest
      simp only [rest,addNode,Nat.add_comm]

variable {pot : Array Int → Potential} {row : Array Int}

theorem result18 (single : alternatives row = [row])
    (a : solve (fromInput row (pot row)) 18 (root (fromInput row (pot row)) white 9 9 0) = ⟨false,c⟩) :
    Cpp.evaluate pot row 18 = ⟨false,c⟩ := by
  rw [←evaluate_eq,evaluate,single,evaluate.loop]
  change orElseRun (solve _ 18 _) _ = _
  rw [a]
  rfl

theorem result17 (single : alternatives row = [row])
    (a : solve (fromInput row (pot row)) 17 (root (fromInput row (pot row)) black 8 9 0) = ⟨false,c⟩)
    (b : solve (fromInput row (pot row)) 16 (root (fromInput row (pot row)) white 8 8 0) = ⟨false,k⟩) :
    Cpp.evaluate pot row 17 = ⟨false,c+k⟩ := by
  rw [←evaluate_eq,evaluate,single,evaluate.loop]
  change orElseRun (orElseRun (solve _ 17 (root _ black 8 9 0)) (fun _ => solve _ 16 (root _ white 8 8 0))) _ = _
  rw [a,b]
  rfl

#print axioms step
end Chess.Cpp.Fused
