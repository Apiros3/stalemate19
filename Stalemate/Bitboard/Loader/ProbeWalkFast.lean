import Stalemate.Generation.Scan.ScanStream
import Stalemate.Search.Victims.VictimGrid

/-! Preserve the original ordered officer recursion for any terminal callback.
    Cache the expensive seed predicates and the code at each square. On a
    placement, decide the new piece's screen just once, then materialize the
    updated masks before testing the next obligation count. -/
namespace Chess.Generator.Scan.Rapid
open Chess.Cpp Chess.Cpp.Victim.Exec Chess.Ledger Chess.Endpoint Chess.Generator.Cpp
open scoped Chess.Generator.Scan.Run
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

private theorem run_eq {x y : Run} (h : x.s=y.s) : x=y := by
  cases x;cases y
  cases h
  congr <;> exact Subsingleton.elim .. 

/-- Returning a structure is essential for the native calling convention.
    A direct function return is eta-expanded by Lean 4.19 and would rebuild
    the entire table on every square lookup. -/
structure PredBank (p : Mask) where
  read : DecidablePred p

@[noinline] def predTable (p : Mask) (dec : DecidablePred p) : PredBank p :=
  let a := cache (fun s => @decide (p s) (dec s))
  ⟨fun s => decidable_of_iff (a.run s=true) (by
    unfold a
    rw [cache_eq,decide_eq_true_eq])⟩

@[noinline] def memoRun (x : Run) : Run :=
  ⟨{ x.s with dst := (cache x.s.dst).run },
   (predTable _ x.occ).read,(predTable _ x.req).read,(predTable _ x.maybe).read,(predTable _ x.caps).read⟩

theorem memoRun_eq (x : Run) : memoRun x=x := by
  apply run_eq
  simp only [memoRun,cache_eq]

@[noinline] def rapidPut (x : Run) (cs : Option Bool) (k i t : Sq) : Run :=
  letI here : DecidablePred (fill x.s.occ t) := Run.dFill _ _
  letI ok : Decidable (MayIgnore (fill x.s.occ t) k t (baseKind i.1)) := by infer_instance
  let needed : DecidablePred (updateReq x.s.occ x.s.req k t (baseKind i.1)) := fun u => by
    letI on : Decidable (u∈squares) := decidable_of_iff _ (mem_squares u).symm
    unfold updateReq
    infer_instance
  let maybe : DecidablePred (x.s.put cs k i t).maybe := fun u => by
    simp only [State.put];infer_instance
  memoRun ⟨x.s.put cs k i t,here,needed,maybe,(x.put cs k i t).caps⟩

theorem rapidPut_eq (x : Run) (cs : Option Bool) (k i t : Sq) :
    rapidPut x cs k i t=x.put cs k i t := by
  simp only [rapidPut,memoRun_eq]
  exact run_eq rfl

@[noinline] def rapidBranches (x : Run) (cs : Option Bool) (k : Sq) : List Run :=
  let u := x.pick
  let lost := if u=none then x.s.act.head?.toList.map x.drop else []
  let slack := x.slack
  if slack<0 then lost else
  lost ++ x.s.act.flatMap fun i =>
    squares.flatMap fun t =>
      if ((u=none ∧ x.s.act.head?=some i) ∨ u=some t) ∧ ¬x.s.occ t ∧ t≠refSquare cs i ∧
          (fare cs i t : Int) ≤ min (x.s.w:Int) (slack+1) then
        let z := rapidPut x cs k i t
        if z.size ≤ min ((x.s.w:Int)-fare cs i t) (x.s.a-1) then [z] else []
      else []

theorem rapidBranches_eq (x : Run) (cs : Option Bool) (k : Sq) :
    rapidBranches x cs k=x.branches cs k := by
  simp only [rapidBranches,Run.branches,rapidPut_eq]

def walkLoop (cs : Option Bool) (k : Sq) (d : Nat) (f : Run → Bool) : Nat → Run → Bool
  | 0, _ => true
  | fuel+1, y =>
    if y.s.act=[] ∨ y.s.w=0 then
      if y.pick=none then f y else true
    else if y.check d then
      (rapidBranches y cs k).all (walkLoop cs k d f fuel)
    else true

theorem walkLoop_eq (cs : Option Bool) (k : Sq) (d : Nat) (f : Run → Bool) (fuel : Nat) :
    walkLoop cs k d f fuel=scanWalk cs k d f fuel := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    funext y
    rw [walkLoop,scanWalk,rapidBranches_eq,ih]

@[noinline] def walk (cs : Option Bool) (k : Sq) (d : Nat) (f : Run → Bool) (fuel : Nat) (y : Run) :=
  walkLoop cs k d f fuel (memoRun y)

theorem walk_eq (cs : Option Bool) (k : Sq) (d : Nat) (f : Run → Bool) (fuel : Nat) (y : Run) :
    walk cs k d f fuel y = scanWalk cs k d f fuel y := by
  rw [walk,walkLoop_eq,memoRun_eq]

#print axioms walk_eq
end Chess.Generator.Scan.Rapid
