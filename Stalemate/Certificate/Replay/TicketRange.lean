import Stalemate.Certificate.Replay.TicketCover
/-! Certificates for contiguous ranges of child indices. The true length
    comes from the Lean generator. -/
namespace Chess.Generator.Scan.Ticket
open Chess.Cpp
def rangeOK (f : Nat → Bool) (base count : Nat) := (List.range' base count).all f

theorem rangeJoin {f : Nat → Bool} {base i j : Nat}
    (a : rangeOK f base i=true) (b : rangeOK f (base+i) j=true) :
    rangeOK f base (i+j)=true := by
  rw [rangeOK,←List.range'_append_1,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨a,b⟩

theorem each {n : Nat} {f : Nat → Bool} (ok : rangeOK f 0 n=true) :
    ∀ i : Fin n, f i.val=true := by
  rw [rangeOK,←List.range_eq_range'] at ok
  exact fun i => List.all_eq_true.mp ok _ (List.mem_range.mpr i.isLt)

def width (i : Nat) (p : List Nat) := (Split.select i p).map fun w => (Split.children w).length

def inside (a b : List Raw) (i : Nat) (p : List Nat) (j : Nat) :=
  part a b i (p++[j])

theorem combine {a b : List Raw} {i : Nat} {p : List Nat} {n : Nat}
    (arity : width i p=some n) (ok : rangeOK (inside a b i p) 0 n=true) :
    part a b i p=true := by
  unfold width at arity
  cases e : Split.select i p with
  | none => simp [e] at arity
  | some w =>
    simp [e] at arity
    subst n
    exact gather e (each ok)

def top (a b : List Raw) (i : Nat) := part a b i []

theorem all_parts {a b : List Raw} (h : rangeOK (top a b) 0 19=true) : cover a b=true :=
  complete (each (n:=batches.length) (f:=top a b) h)
#print axioms all_parts
#print axioms combine
#print axioms rangeJoin
end Chess.Generator.Scan.Ticket
