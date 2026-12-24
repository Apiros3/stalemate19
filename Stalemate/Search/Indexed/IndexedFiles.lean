import Stalemate.Search.Indexed.IndexedMemo
import Stalemate.Search.Victims.DeathChecked

/-! Substituting the indexed program in the final archive criterion.
    Chunks may use independent slot selectors. No computation results are
    postulated or imported by this module. -/
namespace Chess.Cpp.Indexed
open Victim

def rejected (n : Nat) (rows : List Raw) (pot : Raw → Potential) (hash : Node → Nat) :=
  rows.all fun row => !(restart pot hash 15 1500000 row n).found

theorem rejected_eq (n : Nat) (rows : List Raw) (pot : Raw → Potential) (hash : Node → Nat) :
    rejected n rows pot hash = negative n rows pot hash := by
  simp only [rejected,negative,restart_eq]

theorem rejected_append (n : Nat) (xs ys : List Raw) (pot : Raw → Potential)
    (hash : Node → Nat) :
    rejected n (xs ++ ys) pot hash = (rejected n xs pot hash && rejected n ys pot hash) := by
  simp only [rejected,List.all_append]

theorem reslot (pot : Raw → Potential) (n : Nat) (rows : List Raw)
    (a b : Node → Nat) : rejected n rows pot a = rejected n rows pot b := by
  simp only [rejected,decision]

theorem chunks {n : Nat} {rows : List Raw} {pot : Raw → Potential}
    {parts : List (List Raw)} (coverage : ∀ x ∈ rows, ∃ part ∈ parts, x ∈ part)
    (checks : ∀ part ∈ parts, ∃ a, rejected n part pot a=true)
    (hash : Node → Nat) : negative n rows pot hash=true := by
  rw [←rejected_eq]
  apply List.all_eq_true.mpr
  intro x mem
  obtain ⟨ys,part,inside⟩ := coverage x mem
  obtain ⟨a,pass⟩ := checks ys part
  rw [reslot pot n ys a hash] at pass
  exact List.all_eq_true.mp pass x inside

theorem checked {n : Nat} {rows : List Raw} {pot : Raw → Potential}
    {hash : Node → Nat} (filters : Retains n rows) (numbers : Audited rows pot)
    (decisions : rejected n rows pot hash=true) : CheckedFiles n rows pot hash :=
  ⟨filters,numbers,by rwa [←rejected_eq]⟩

theorem minimum {odd even : List Raw} {u v : Raw → Potential} {a b : Node → Nat}
    (keepOdd : Retains 17 odd) (keepEven : Retains 18 even)
    (auditOdd : Audited odd u) (auditEven : Audited even v)
    (oddOK : rejected 17 odd u a=true)
    (evenOK : rejected 18 even v b=true) : LeastStalemate 19 :=
  minimum_of_files (checked keepOdd auditOdd oddOK) (checked keepEven auditEven evenOK)

#print axioms chunks
#print axioms minimum
end Chess.Cpp.Indexed
