import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Traversal.BitVisit
import Stalemate.Search.Memo.MemoLimit
namespace BitSearch.Correct
open Chess.Cpp
set_option maxHeartbeats 600000

/-- Install a reference answer in the actual accumulator. Threshold zero
    means unbounded. The 2 status is a restart, never evidence of rejection. -/
def encode (limit : Nat) (before : BitSearch.Acc) (ans : Answer) : BitSearch.Acc :=
  if limit ≠ 0 ∧ limit < before.count + ans.nodes then
    ⟨2,limit,before.tab⟩
  else ⟨ans.found.toNat,before.count + ans.nodes,before.tab⟩

def bump (a : BitSearch.Acc) : BitSearch.Acc := {a with count:=a.count+1}

theorem encode_add (l : Nat) (a : BitSearch.Acc) (v : Answer) :
    encode l a (addNode v) = encode l (bump a) v := by
  simp only [encode,addNode,bump,Nat.add_assoc,Nat.add_comm 1]

theorem encode_zero {a : BitSearch.Acc} (l : Nat) (ha : a.status = 0)
    (hc : l=0 ∨ a.count ≤ l) :
    encode l a ⟨false,0⟩ = a := by
  have safe : ¬(l ≠ 0 ∧ l < a.count+0) := by arith
  cases a
  simp_all [encode]

theorem encode_one {a : BitSearch.Acc} {l : Nat} (ha : a.status = 0)
    (hc : l=0 ∨ a.count < l) :
    encode l a ⟨false,1⟩ = bump a := by
  have safe : ¬(l ≠ 0 ∧ l < a.count+1) := by arith
  simp [encode,bump,safe,ha]

theorem encode_cons {a : BitSearch.Acc} {l : Nat} (x y : Answer) :
    encode l a (Chess.Cpp.orElseRun x (fun _ => y)) =
    let out := encode l a x
    if out.status != 0 then out else encode l out y := by
  by_cases first : l ≠ 0 ∧ l < a.count+x.nodes
  · have rest : l ≠ 0 ∧ l < a.count+(x.nodes+y.nodes) := by arith
    cases h : x.found <;> simp only [encode,orElseRun,h,if_pos first,
      if_pos rest,Bool.false_eq_true,if_false,if_true] <;> rfl
  · cases h : x.found <;> simp only [encode,orElseRun,h,if_neg first,
      Bool.false_eq_true,if_false,if_true,Nat.add_assoc] <;> rfl

inductive Paired {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Paired R [] []
  | cons {x y xs ys} : R x y → Paired R xs ys → Paired R (x::xs) (y::ys)

variable {opt : Run} {r : Chess.Cpp.Config} {rel : Frame → Node → Prop} {f : Nat}

theorem visit_eq
    (recCalls : ∀ x n, rel x n → ∀ a : BitSearch.Acc, a.status=0 →
      (opt.cutoff=0 ∨ a.count ≤ opt.cutoff) →
      x.apply (go opt f) a = encode opt.cutoff a (solve r f n))
    {xs : List Frame} {ms : List Chess.Move} {n : Node}
    (align : Paired (fun y m => rel y (child r n m)) xs ms)
    {a : BitSearch.Acc} (zero : a.status=0) (lim : opt.cutoff=0 ∨ a.count ≤ opt.cutoff) :
    visit (go opt f) xs a =
      encode opt.cutoff a (Chess.Cpp.visit (fun m => solve r f (child r n m)) ms) := by
  induction align generalizing a with
  | nil => exact (encode_zero _ zero lim).symm
  | @cons y m ys ms ok _ ih =>
    rw [visit,Chess.Cpp.visit,recCalls y _ ok _ zero lim]
    change _ = encode opt.cutoff a
      (orElseRun (solve r f (child r n m))
        (fun _ => Chess.Cpp.visit (fun i => solve r f (child r n i)) ms))
    rw [encode_cons]
    dsimp only
    split
    · rfl
    · rename_i no
      apply ih
      · simpa using no
      · unfold encode at no ⊢
        split
        · right;exact Nat.le_refl _
        · rename_i bound; dsimp; arith
#print axioms visit_eq
end BitSearch.Correct
