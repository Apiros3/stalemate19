import CppCriterion
import NodeProof

/-! A direct connection to the results field of Remaining. All rows in a
    sample share a single lookup function. No inference about unlisted
    rows or the validity of the supplied prices is made. -/
namespace Chess.Cpp.KernelBench

structure Entry (n : Nat) where
  row : Raw
  tariff : Raw → Potential
  unique : alternatives row = [row]
  bad : (evaluate tariff row n).found = false

variable {n : Nat}

def prices : List (Entry n) → Raw → Potential
  | [],_ => ⟨0,fun _ _ => 0⟩
  | e::rest,x => if e.row=x then e.tariff x else prices rest x

theorem lookup (xs : List (Entry n)) (x : Raw) (mem : x ∈ xs.map Entry.row) :
    ∃ e : Entry n, x=e.row ∧ prices xs x=e.tariff x := by
  induction xs with
  | nil => contradiction
  | cons e rest ih =>
    rw [prices]
    by_cases hit : e.row=x
    · exact ⟨e,hit.symm,by rw [if_pos hit]⟩
    · rw [if_neg hit]
      exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm hit))

theorem checked (xs : List (Entry n)) (hash : Node → Nat) :
    negative n (xs.map Entry.row) (prices xs) hash=true := by
  apply List.all_eq_true.mpr
  intro x mem
  obtain ⟨e,rfl,same⟩ := lookup xs x mem
  have h := e.bad
  simp only [MemoDFS.cpp_restart, evaluate, e.unique, evaluate.loop, same] at h ⊢
  simp [h]

theorem bad_of_count {x : Raw} {p : Raw → Potential} {nodes : Nat}
    (full : evaluate p x n = ⟨false,nodes⟩) : (evaluate p x n).found=false := by
  rw [full]

#print axioms checked
end Chess.Cpp.KernelBench
