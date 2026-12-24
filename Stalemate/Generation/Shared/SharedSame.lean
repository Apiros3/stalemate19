import Stalemate.Generation.Traversal.TraversalEngine
namespace Chess.Generator.Scan.Sprint
open Chess.Kind Ledger Endpoint Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp Chess.Post
open Rapid Cover
open scoped Geo Plain
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000

theorem fixedField (x : Run) (cs : Option Bool) (sub : List Sq) (u v n m i : Nat)
    (h : i ≠ 17) (q : i ≠ 22) : getF (x.row n cs sub u) i = getF (x.row m cs sub v) i := by
  simp only [getF,Run.row,List.getElem?_toArray]
  by_cases lt : i < (origins.map x.s.output).length
  · rw [List.getElem?_append_left lt,List.getElem?_append_left lt]
  rw [List.getElem?_append_right (Nat.le_of_not_lt lt),List.getElem?_append_right (Nat.le_of_not_lt lt)]
  simp only [List.length_map,origins_length] at *
  have e : i-16≠1 := by omega
  have f : i-16≠6 := by omega
  generalize i-16=j at *
  match j with
  | 0 => rfl
  | 1 => contradiction
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => contradiction
  | _+7 => rfl

theorem origin_index (i : Sq) (h : i∈origins) : index i<16 := by
  have hh : ∀ i∈origins, index i<16 := by decide
  exact hh i h

theorem equalInput (x : Run) (cs : Option Bool) (sub : List Sq) (u v n m : Nat) :
    Match.input (x.row n cs sub u)=Match.input (x.row m cs sub v) := by
  have eq := fixedField x cs sub u v n m
  have seats : Match.seated (x.row n cs sub u)=Match.seated (x.row m cs sub v) := by
    funext t; apply propext
    apply exists_congr
    intro o; apply and_congr_right;intro h
    have b := origin_index o h
    simp only [rowTargets,eq (index o) (by omega) (by omega)]
  apply Match.input_ext
  · change Match.kingSeat _ = Match.kingSeat _
    unfold Match.kingSeat rowTargets
    rw [eq (index (4,0)) (by decide) (by decide)]
  · exact seats
  · funext t
    simp only [Match.input,pinList,eq 18 (by decide) (by decide)]
  · funext t
    simp only [Match.input,Cpp.blockList,eq 19 (by decide) (by decide)]

section
open Plain Plain.Fast
variable {a b : Raw} (h : Match.input a=Match.input b)
include h

private theorem eqPerm (j : Job) (u : Sq) (z : Kind) :
    permitted a j u z=permitted b j u z := by
  cases j <;> simp only [permitted,h]

private theorem eqCandidate (j : Job) (u : Sq) (z y : Kind) :
    candidate a j u z y = candidate b j u z y := by
  have e : (candidate a j u z y).op=(candidate b j u z y).op := by
    rw [candidate_eq,candidate_eq,h]
  revert e
  cases candidate a j u z y;cases candidate b j u z y
  intro e; cases e; congr 1; exact Subsingleton.elim _ _

private theorem eqPool (j : Job) : Plain.pool a j=Plain.pool b j := by
  simp only [Plain.pool,eqPerm h,eqCandidate h,h]

private theorem eqExtra : Plain.extras a=Plain.extras b := by
  have ce (x y : Choice) (eq : x.op=y.op) : x=y := by
    cases x; cases y; cases eq; congr 1; exact Subsingleton.elim _ _
  simp only [Plain.extras,h]
  apply congrArg (fun p => squares.flatMap p)
  funext t
  apply congrArg (fun p => kinds.flatMap p)
  funext z
  split
  · apply congrArg (fun x => [x])
    apply ce; simp only [h]
  · rfl

private theorem eqScope :
    active ⟨(Match.input a).escape,Geo.dEscape a⟩=active ⟨(Match.input b).escape,Geo.dEscape b⟩ := by
  unfold active;apply List.filter_congr;intro t _
  simp only [Left.active,h]

theorem eqQuick (budget : Int) : quick a budget=quick b budget := by
  have mand (scope : List Sq) : mandatory a scope=mandatory b scope := by
    funext j; simp only [mandatory,eqPool h]
  rw [quick_eq,quick_eq,←test_eq,←test_eq]
  simp only [Plain.Fast.test,Geo.jobs_eq,Plain.debit_eq,Plain.Fast.optional,mand,eqExtra h,eqScope h,h]
end
#print axioms eqQuick
end Chess.Generator.Scan.Sprint
