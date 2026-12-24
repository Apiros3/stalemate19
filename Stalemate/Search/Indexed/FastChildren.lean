import Stalemate.Constructive.Lists
import Stalemate.Search.Reference.SearchSetup

/-! Fused move generation for the uncached C++ search. Source and destination
    tests precede construction of moves. A promotion's four choices share
    their pseudo-legality test. Castle ordering is unchanged. -/
attribute [local simp high] List.finite_filter_eq_nil_iff
namespace Chess.Cpp.Fused
open Kind Ledger Groups
variable {r : Config} {n : Node} {ex sp : Nat} {t : Tests}

def sources (r : Config) (n : Node) (ex : Nat) (s : Sq) : Bool :=
  owns n.p n.p.turn s &&
    sourceOK r.tg n.p n.l n.pending ex (asKind n.p s) ⟨s,s,queen⟩

def dests (n : Node) (t : Tests) (sp : Nat) (q : Sq) : Bool :=
  t.dst n.p n.a sp q && canLand n.p q

def choices (c : Side) (k : Kind) (q : Sq) : List Kind :=
  if promotes c k q then [queen,rook,bishop,knight] else [queen]

def tailOK (r : Config) (n : Node) (ex sp : Nat) (k : Kind) (m : Move) :=
  stepOK r.tg n.p n.l n.pending ex sp k m &&
    decide (0 ≤ n.slack + change r n k m) && allowed n.p k m

def slice (r : Config) (n : Node) (ex sp : Nat) (s q : Sq) :=
  let k := asKind n.p s
  if pseudo n.p k ⟨s,q,queen⟩ then
    ((choices n.p.turn k q).map (fun z => Move.mk s q z)).filter (tailOK r n ex sp k)
  else []

def rows (r : Config) (n : Node) (ex sp : Nat) (t : Tests) :=
  let dst := bits.filter (dests n t sp)
  (bits.filter (sources r n ex)).flatMap fun s => dst.flatMap (slice r n ex sp s)

def children (r : Config) (n : Node) (ex sp : Nat) (t : Tests) :=
  let xs := rows r n ex sp t
  let joint := fun (m : Move) => isCastle (asKind n.p m.src) m
  xs.filter (fun m => !joint m) ++ xs.filter joint

private theorem bind_cut {α β : Type} {xs : List α} {f g : α → List β} {p : α → Bool}
    (h : ∀ a ∈ xs, f a = if p a then g a else []) :
    xs.flatMap f = (xs.filter p).flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),
      List.filter_cons]
    split <;> simp

theorem rows_eq (r : Config) (n : Node) (ex sp : Nat) (t : Tests) :
    rows r n ex sp t = (offers n.p).filter (admissible r n ex sp t) := by
  unfold offers rows
  rw [List.filter_flatMap]
  symm
  apply bind_cut
  intro s _
  by_cases own : owns n.p n.p.turn s=true
  · rw [if_pos own, List.filter_flatMap]
    by_cases src : sources r n ex s=true
    · rw [if_pos src]
      have on := ((Bool.and_eq_true ..).mp src).2
      apply bind_cut
      intro q _
      change ((choices n.p.turn (asKind n.p s) q).map (fun z => Move.mk s q z)).filter
        (admissible r n ex sp t) =
        if dests n t sp q then slice r n ex sp s q else []
      by_cases dst : dests n t sp q = true
      · rw [if_pos dst, slice]
        obtain ⟨dest,land⟩ := (Bool.and_eq_true ..).mp dst
        by_cases go : pseudo n.p (asKind n.p s) ⟨s,q,queen⟩ = true
        · rw [if_pos go]
          apply List.filter_congr
          intro m hm
          obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
          have go' : pseudo n.p (asKind n.p s) ⟨s,q,z⟩ = true := go
          have on' : sourceOK r.tg n.p n.l n.pending ex (asKind n.p s) ⟨s,q,z⟩ = true := on
          simp only [admissible,on',dest,land,go',Bool.true_and,tailOK]
        · rw [if_neg go]
          apply List.finite_filter_eq_nil_iff.mpr
          intro m hm
          obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
          have go' : pseudo n.p (asKind n.p s) ⟨s,q,z⟩ ≠ true := go
          simp [admissible,go']
      · rw [if_neg dst]
        apply List.finite_filter_eq_nil_iff.mpr
        intro m hm
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
        intro bad
        simp only [admissible,Bool.and_eq_true] at bad
        exact dst ((Bool.and_eq_true ..).mpr ⟨bad.1.1.1.1.1.2,bad.1.1.1.1.2⟩)
    · rw [if_neg src]
      apply List.flatMap_eq_nil_iff.mpr
      intro q _
      apply List.finite_filter_eq_nil_iff.mpr
      intro m hm
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
      intro bad
      simp only [admissible,Bool.and_eq_true] at bad
      exact src ((Bool.and_eq_true ..).mpr ⟨own,bad.1.1.1.1.1.1⟩)
  · simp [own,sources]

theorem children_eq (r : Config) (n : Node) (ex sp : Nat) (t : Tests) :
    children r n ex sp t = Cpp.children r n ex sp t := by
  unfold children Cpp.children
  rw [rows_eq]

def solve (r : Config) : Nat → Node → Answer
  | fuel, n =>
    match inspect r n with
    | .reject => ⟨false, if n.slack < 0 then 0 else 1⟩
    | .success => ⟨true,1⟩
    | .branch ex sp t => match fuel with
      | 0 => ⟨false,1⟩
      | d+1 => addNode (visit (fun m => solve r d (child r n m)) (children r n ex sp t))
termination_by structural fuel => fuel

theorem solve_eq (r : Config) (fuel : Nat) (n : Node) :
    solve r fuel n = Cpp.solve r fuel n := by
  induction fuel generalizing n with
  | zero => rw [solve.eq_1,Cpp.solve.eq_1]; cases inspect r n <;> rfl
  | succ d ih =>
    rw [solve.eq_1, Cpp.solve.eq_1]
    cases inspect r n <;> simp only [ih,children_eq]

def search (r : Config) (n : Node) := solve r n.rank n
def run (r : Config) (plies : Nat) :=
  if plies = 18 then search r (root r white 9 9 0)
  else orElseRun (search r (root r black (plies/2) ((plies+1)/2)
            (if plies%2=0 then 1 else 0))) fun _ =>
        search r (root r white (plies/2) (plies/2) 0)

theorem run_eq (r : Config) (plies : Nat) : run r plies = Cpp.run r plies := by
  simp only [run, Cpp.run, search, Cpp.search, solve_eq]

def evaluate (pot : Array Int → Potential) (xs : Array Int) (plies : Nat) : Answer :=
  let rec loop : List (Array Int) → Answer
    | [] => ⟨false,0⟩
    | x::rest => orElseRun (run (fromInput x (pot x)) plies) (fun _ => loop rest)
  loop (alternatives xs)

theorem evaluate_eq (pot : Array Int → Potential) (xs : Array Int) (plies : Nat) :
    evaluate pot xs plies = Cpp.evaluate pot xs plies := by
  unfold evaluate Cpp.evaluate
  generalize alternatives xs = rs
  induction rs with
  | nil => rfl
  | cons x xs ih => simp only [evaluate.loop, Cpp.evaluate.loop, run_eq, ih]

#print axioms evaluate_eq
end Chess.Cpp.Fused
