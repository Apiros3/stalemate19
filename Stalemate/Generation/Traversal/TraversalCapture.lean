import Stalemate.Search.Reserve.ReserveFast
import Stalemate.Generation.Capture.CapPipeline
import Stalemate.Generation.Capture.CapCache

/-! One shared victim computation for both the base price and the capture
    metric. Precompute the static sliding paths and avoid updating settled
    labels. The equalities include out-of-board inputs. -/
namespace Chess.Post.Capture.Sprint
open Chess.Cpp Chess.Cpp.Victim.Exec Ledger Kind Wave
set_option maxHeartbeats 1100000

def cells (s t : Sq) := squares.filter (between s t)
def paths := cache fun s => cache (cells s)
def path (s t : Sq) := (paths.run s).run t

theorem path_eq (s t : Sq) : path s t=squares.filter (between s t) := by
  simp only [path,paths,cache_eq,cells]

def clear (f : Surface) (k : Kind) (s t : Sq) :=
  match k with
  | pawn => decide (s.1=t.1 ∧ s.2=t.2+2) == false || !f.wall (s.1,5)
  | rook | bishop | queen => (path s t).all fun u => !f.wall u
  | _ => true

theorem clear_eq (f : Surface) (k : Kind) (s t : Sq) :
    clear f k s t=clearWay f k s t := by
  cases k <;> simp only [clear,clearWay,path_eq,List.all_filter] <;> rfl

def toll (f : Surface) (k : Kind) (s t : Sq) :=
  if s≠t ∧ Routes.shape k s t=true ∧ isCastle k ⟨s,t,queen⟩=false ∧
      f.wall t=false ∧ clear f k s t=true then weight f k s t else Wave.top

theorem toll_eq (f : Surface) (k : Kind) : toll f k=arc f k := by
  funext s t
  simp only [toll,clear_eq,arc]

@[noinline] def next (e : Arc) (d : Wave.Box) (c : Nat) (xs : List Sq) :=
  tab fun t => if d.run t ≤ c then d.run t else
    best (fun s => c+e s t) xs (d.run t)

theorem next_eq (e : Arc) (d : Wave.Box) (c : Nat) (xs : List Sq) :
    (next e d c xs).run=relax e d.run c xs := by
  rw [next,tab_eq]
  funext t
  split
  · next h => exact (freeze e xs h).symm
  · rw [relax,stored]

@[noinline] def rounds (e : Arc) : Nat → List Sq → Wave.Box → Wave.Box
  | 0,_,d => d
  | n+1,xs,d =>
    let c := best d.run xs top
    if c<top then
      rounds e n (rest xs d.run c) (next e d c (Wave.front xs d.run c))
    else d

theorem rounds_eq (e : Arc) (n : Nat) (xs : List Sq) (d : Wave.Box) :
    (rounds e n xs d).run=Wave.sweep e n xs d.run := by
  induction n generalizing xs d with
  | zero => rfl
  | succ n ih =>
    rw [rounds,Wave.sweep]
    split
    · rw [ih,next_eq]
    · rfl

@[noinline] def column (f : Surface) (k : Kind) (start : Wave.Labels) :=
  rounds (toll f k) 64 squares (tab (fun s => min top (start s)))

theorem column_eq (f : Surface) (k : Kind) (start : Wave.Labels) :
    (column f k start).run=visit (arc f k) start := by
  simp only [column,rounds_eq,tab_eq,toll_eq,Wave.visit,stored]

@[noinline] def finish (f : Surface) (old : Cache (Kind × Nat)) : Metric :=
  let start := fun s : Sq => if s.2=0 then
    Wave.best (fun i => old.lookup (pawn,i) s) files Wave.top else Wave.top
  let fresh := memo [queen,rook,bishop,knight] (fun k => column f k start)
  { metric f with cost := fun s k a =>
      match a with
      | none => if k=king ∨ k=pawn then Wave.top else fresh.lookup k s
      | some o => if k=pawn ∧ (s.2=0 ∨ o.2≠1 ∨ 8≤o.1) then Wave.top
                  else old.lookup (k,o.1) s }

def build (f : Surface) : Metric :=
  let old := memo keys (fun j => column f j.1 (seed j.1 j.2))
  finish f old

theorem build_eq (f : Surface) : build f=fastMetric f := by
  simp only [build,finish,fastMetric,assembled,memo_eq,column_eq,quick_eq]
  rfl

namespace Reserve
open Chess.Cpp.Victim Chess.Cpp.Victim.Exec.Fast Chess.Cpp.Survivor Chess.Cpp.Deaths

/-- Avoid rebuilding the stationary piece list in every obstacle lookup. -/
@[noinline] def normal (cs : Option Bool) (fixed : List Sq) :=
  Fast.paths cs fun a s => fixed.any fun b => decide (b ≠ a ∧ s=refSquare cs b)

@[noinline] def paired (cs : Option Bool) (fixed : List Sq) (kingHome : Bool) :=
  Fast.paths cs fun a s =>
    (fixed.any fun b => decide (b ≠ a ∧ s=refSquare cs b)) ||
      (involved cs a && decide (a≠(4,0) ∧ kingHome=true ∧ s=refSquare cs (4,0)))

def table (x : Work) (bits : Nat) := normal x.cs (solidCells x.cs x.tg (unpack bits))

def victims (x : Work) (bits : Nat) (t : Deaths.Table) :=
  if x.cs=none then t else
    paired x.cs (solidCells x.cs x.tg (unpack bits)) (isHome x.cs x.tg (unpack bits) (4,0))

def one (x : Work) (spare e : Nat) (c : Costs) :=
  let k := charged x.cs x.tg e
  if k ≤ spare then
    let t := table x e
    let cost := first (fun u => x.tryMore e t (u-k)) (spare+1-k) k
    if cost ≤ spare then update c (victims x e t) x.tg cost (spare-cost)
    else c
  else c

theorem one_eq (x : Work) (spare e : Nat) (c : Costs) :
    one x spare e c=x.oneMask spare e c := by rfl

def go (x : Work) (spare home : Nat) : Nat → Nat → Costs → Costs
  | 0, _, c => c
  | fuel+1, e, c =>
    let out := one x spare e c
    if spare < 2 then out
    else
      let next := (e + 256 - home) &&& home
      if next=0 then out else go x spare home fuel next out

theorem go_eq (x : Work) (spare home fuel e : Nat) (c : Costs) :
    go x spare home fuel e c=x.go spare home fuel e c := by
  induction fuel generalizing e c with
  | zero => rfl
  | succ n ih => simp only [go,Work.go,one_eq,ih]

def surface (x : Raw) : Nat × Surface :=
  let cs := modeOf x
  let spare := getF x 17
  let p := position (rowTargets x)
  let board := cache p.board
  let q : Pos := {p with board := board.run}
  let l := (cache (identities (rowTargets x))).run
  let tg := (cache (actual q l)).run
  let r := Work.mk cs q l tg
  let c := if spare < 0 ∨ initOK (Fast.blank cs) q l ≠ true then empty
    else go r spare.toNat (mask (optional cs tg)) 256 0 empty
  let victims := cache c.atSq
  let walls := cache (stationary tg spare)
  (c.base,⟨walls.run,victims.run⟩)

theorem surface_eq (x : Raw) : surface x=Exec.Fast.evaluateRow x := by
  simp only [surface,go_eq,Exec.Fast.evaluateRow]

end Reserve

@[noinline] def prices (r : Raw) : Nat × Metric :=
  let out := Reserve.surface r
  (out.1,build out.2)

theorem prices_eq (r : Raw) :
    prices r=(Capture.base r,Capture.fastMetric (Capture.plan r)) := by
  simp only [prices,Reserve.surface_eq,Victim.Exec.Fast.evaluateRow_eq,build_eq,Capture.base,Capture.plan]

#print axioms prices_eq
end Chess.Post.Capture.Sprint
