import Stalemate.Search.Indexed.FastChildren

/-! Array-backed lookups for the original DFS, with equalities for every
    configuration. The index stores the first square of each White piece in
    the exact order of findWhite, even on a non-unique label assignment. -/
namespace Chess.Cpp.Indexed
open Ledger Groups Kind

def table {α : Type} (f : Sq → α) :=
  Array.ofFn (fun i : Fin 64 => f (i.val%8,i.val/8))

def lookup {α : Type} (a : Array α) (f : Sq → α) : Sq → α :=
  fun s => if s.1<8 ∧ s.2<8 then
    match a[index s]? with
    | some v => v
    | none => f s
  else f s

theorem flat_eq {α : Type} (f : Sq → α) : lookup (table f) f = f := by
  funext s
  unfold lookup table
  simp only [Array.getElem?_ofFn]
  split
  · have small : index s<64 := by unfold index; omega
    rw [dif_pos small]
    have pair : (index s % 8,index s / 8)=s := by
      apply Prod.ext <;> simp only [index] <;> omega
    exact congrArg f pair
  · rfl

def pack (n : Node) : Node :=
  let board := table n.p.board
  let labels := table n.l
  {n with p:={n.p with board:=lookup board n.p.board}, l:=lookup labels n.l}

theorem pack_eq (n : Node) : pack n=n := by simp [pack,flat_eq]

abbrev Locations := Array (Option (Sq × Kind))

def locate (p : Pos) (l : Labels) : List Sq → Locations
  | [] => Array.replicate 16 none
  | s::ss =>
    let a := locate p l ss
    match p.board s with
    | some (true,k) =>
      let o := (l s).origin
      if o.1<8 ∧ o.2<2 then a.setIfInBounds (index o) (some (s,k)) else a
    | _ => a

theorem slots (p : Pos) (l : Labels) (xs : List Sq) :
    (locate p l xs).size=16 := by
  induction xs with
  | nil => simp [locate]
  | cons s ss ih =>
    rw [locate]
    cases h : p.board s with
    | none => exact ih
    | some a =>
      rcases a with ⟨_|_,k⟩
      · exact ih
      · simp [ih]; split <;> simp [ih]

theorem sameFind (p : Pos) (l : Labels) (xs : List Sq) (o : Sq)
    (small : o.1<8 ∧ o.2<2) :
    (locate p l xs)[index o]?.getD none =
    (xs.find? fun s => decide ((l s).origin=o ∧ (p.board s).map Prod.fst=some white)).map
      fun s => (s,((p.board s).getD (white,pawn)).2) := by
  have lim : index o<16 := by unfold index; omega
  induction xs with
  | nil => simp [locate, Array.getElem?_replicate,lim]
  | cons s ss ih =>
    rw [locate,List.find?_cons]
    cases h : p.board s with
    | none => simpa [white] using ih
    | some a =>
      rcases a with ⟨_|_,k⟩
      · simpa [white] using ih
      · by_cases eq : (l s).origin=o
        · simp [eq,small,Array.getElem?_setIfInBounds,slots,lim,white,h]
        · have ne : (l s).origin.1<8 ∧ (l s).origin.2<2 → index (l s).origin ≠ index o := by
            intro win bad
            exact eq (Prod.ext (by unfold index at bad; omega) (by unfold index at bad; omega))
          by_cases win : (l s).origin.1<8 ∧ (l s).origin.2<2
          · simp [win,Array.getElem?_setIfInBounds,ne win,eq,ih,white]
          · simp [win,eq,ih,white]

def focus (r : Config) (n : Node) : Nat :=
  if possibleCastle n.p n.pending then
    let a := locate n.p n.l squares
    (if n.pending.isSome then 1 else 0) + (origins.map fun o =>
      match r.tg o with
      | none => 0
      | some goal =>
        match a[index o]?.getD none with
        | none => 99
        | some (s,k) => priceAt n.pending o s k goal).sum
  else 99

attribute [local irreducible] locate

theorem focus_eq (r : Config) (n : Node) : focus r n = dNeed r n := by
  unfold focus dNeed need
  split
  · apply congrArg (fun xs : List Nat => (if n.pending.isSome then 1 else 0) + xs.sum)
    apply List.map_congr_left
    intro o ho
    have all : (origins.all fun o => decide (o.1<8 ∧ o.2<2))=true := by decide +kernel
    have lim := of_decide_eq_true (List.all_eq_true.mp all o ho)
    simp only [contribution,findWhite,sameFind n.p n.l squares o lim]
    cases r.tg o <;> rfl
  · rfl

def view (r : Config) (n : Node) : View :=
  if n.slack < 0 then .reject else
  let d := focus r n
  if n.w < d ∨ n.doomed < 0 then .reject else
  let sp := spare n d
  let cap := owed r n
  if n.a < cap then .reject else
  if done n cap d then .success else
  if timeLeft n then
    let t := masks r n cap sp
    if t.pass n.a cap sp then .branch (n.w-d) sp t else .reject
  else .reject

theorem view_eq (r : Config) (n : Node) : view r n = inspect r n := by
  simp only [view,inspect,focus_eq]

def solve (r : Config) : Nat → Node → Answer
  | fuel, cur =>
    let n := pack cur
    match view r n with
    | .reject => ⟨false, if n.slack < 0 then 0 else 1⟩
    | .success => ⟨true,1⟩
    | .branch ex sp t => match fuel with
      | 0 => ⟨false,1⟩
      | d+1 => addNode (visit (fun m => solve r d (child r n m)) (Fused.children r n ex sp t))
termination_by structural fuel => fuel

theorem solve_eq (r : Config) (fuel : Nat) (n : Node) :
    solve r fuel n = Cpp.solve r fuel n := by
  induction fuel generalizing n with
  | zero => rw [solve.eq_1,Cpp.solve.eq_1,pack_eq,view_eq]; cases inspect r n <;> rfl
  | succ d ih =>
    rw [solve.eq_1,Cpp.solve.eq_1,pack_eq,view_eq]
    cases inspect r n <;> simp only [ih,Fused.children_eq]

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
end Chess.Cpp.Indexed
