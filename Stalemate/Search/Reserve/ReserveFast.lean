import Stalemate.Search.Reserve.ReservePath
import Stalemate.Search.Reserve.ReservePeel
/-! Hoist the table for an entire mask across budget probes, cache the three
    empty geometries and reuse distances for the victim update when the
    castling obstacle is absent. -/
namespace Chess.Cpp.Victim.Exec.Fast
open Ledger Deaths Survivor Reconstruct Generator.Cpp
attribute [local irreducible] levels

def paths (cs : Option Bool) (obs : Sq → Sq → Bool) : Deaths.Table :=
  let saved := officers fun a =>
    let cell := cache (obs a)
    distances (refSquare cs a) a cell
  { mode := cs, obstacle := obs, path := fun a => (saved.run a).run }

theorem paths_eq (cs : Option Bool) (obs : Sq → Sq → Bool) : paths cs obs=bfs cs obs := by
  simp only [paths,bfs,officers_eq,distances_eq]

def blank : Option Bool → Deaths.Table
  | none => paths none fun _ _ => false
  | some false => paths (some false) fun _ _ => false
  | some true => paths (some true) fun _ _ => false

theorem blank_eq (cs : Option Bool) : blank cs=bfs cs (fun _ _ => false) := by
  rcases cs with _|(_|_) <;> exact paths_eq _ _

structure Work where
  cs : Option Bool
  q : Pos
  l : Labels
  tg : Targets

def Work.table (x : Work) (bits : Nat) := paths x.cs (quickSolid x.cs x.tg (unpack bits))

def Work.tryMore (x : Work) (bits : Nat) (t : Deaths.Table) (left : Nat) :=
  let extra := unpack bits
  let funds := Keys.spend (signature x.q x.l) x.cs + left + 2 * forced x.cs x.tg + 2 * pop bits
  let bill := survivorBill t extra x.tg
  if bill ≤ funds then
    let r := initialMask t x.tg extra x.q x.l (funds-bill)
    let marked := cache (Peel.markLive t extra x.q x.l r)
    Peel.trial t x.q marked.run (scanOrder x.tg) 65 r
  else false

theorem Work.more_eq (x : Work) (bits : Nat) :
    x.tryMore bits (x.table bits) = memoPlay x.cs x.q x.l x.tg bits := by
  funext left; rw [Work.table,quickSolid_eq,paths_eq]
  simp only [Work.tryMore,Peel.markLive_eq,Peel.trial_eq,memoPlay]

def Work.victims (x : Work) (bits : Nat) (t : Deaths.Table) :=
  if x.cs=none then t else paths x.cs (quickBarriers x.cs x.tg (unpack bits))

theorem Work.victims_eq (x : Work) (bits : Nat) :
    x.victims bits (x.table bits) = victimTable x.cs x.tg (unpack bits) := by
  simp only [Work.victims,Work.table,quickSolid_eq,paths_eq,quickBarriers_eq,victimTable]
  split
  · next h =>
    rw [h]
    have eq : barriers none x.tg (unpack bits) = solid none x.tg (unpack bits) := by
      funext a s; simp [barriers,involved]
    rw [eq]
  · rfl

def Work.oneMask (x : Work) (spare e : Nat) (c : Costs) :=
  let k := charged x.cs x.tg e
  if k ≤ spare then
    let t := x.table e
    let cost := first (fun u => x.tryMore e t (u-k)) (spare+1-k) k
    if cost ≤ spare then update c (x.victims e t) x.tg cost (spare-cost)
    else c
  else c

theorem Work.oneMask_eq (x : Work) (spare e : Nat) (c : Costs) :
    x.oneMask spare e c = Exec.one x.cs x.tg (memoPlay x.cs x.q x.l x.tg) spare e c := by
  simp only [Work.oneMask,Work.more_eq,Work.victims_eq,Exec.one,needed]

def Work.go (x : Work) (spare home : Nat) : Nat → Nat → Costs → Costs
  | 0, _, c => c
  | fuel+1, e, c =>
    let out := x.oneMask spare e c
    if spare < 2 then out
    else
      let next := (e + 256 - home) &&& home
      if next=0 then out else x.go spare home fuel next out

theorem Work.go_eq (x : Work) (spare home fuel e : Nat) (c : Costs) :
    x.go spare home fuel e c =
      Exec.sweep x.cs x.tg (memoPlay x.cs x.q x.l x.tg) spare home fuel e c := by
  induction fuel generalizing e c with
  | zero => rfl
  | succ n ih => simp only [Work.go,Exec.sweep,Work.oneMask_eq,ih]

def evaluateRow (x : Raw) : Nat × Surface :=
  let cs := modeOf x
  let spare := getF x 17
  let p := position (rowTargets x)
  let board := cache p.board
  let q : Pos := {p with board := board.run}
  let l := (cache (identities (rowTargets x))).run
  let tg := (cache (actual q l)).run
  let r := Work.mk cs q l tg
  let c := if spare < 0 ∨ initOK (blank cs) q l ≠ true then empty
    else r.go spare.toNat (mask (optional cs tg)) 256 0 empty
  let victims := cache c.atSq
  let walls := cache (stationary tg spare)
  (c.base,⟨walls.run,victims.run⟩)

theorem evaluateRow_eq (x : Raw) : evaluateRow x=Exec.evaluateRow x := by
  simp only [evaluateRow,Exec.evaluateRow,blank_eq,Work.go_eq,Exec.prices]

#print axioms evaluateRow_eq
end Chess.Cpp.Victim.Exec.Fast
