import Stalemate.Generation.Traversal.TraversalPlan
import Stalemate.Generation.Traversal.TraversalEnd
import Stalemate.Generation.Traversal.TraversalTerminal

namespace Chess.Generator.Scan.Sprint
open Chess.Kind Ledger Endpoint Reconstruct Chess.Cpp Chess.Cpp.Survivor Chess.Generator.Cpp
open Rapid Run BitSearch.Fast
open scoped Run Geo
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

namespace Indexed

def emissions (x : Run) (f : Frame) :=
  (origins.filter fun i =>
    let c := x.s.output i
    let t := Keys.dest c
    decide (0 ≤ c ∧ ((i.2=0 ∧ x.s.maybe t ∧ QuickEnd.mobile f t (baseKind i.1)=true) ∨
       (i.2=1 ∧ 64 ≤ c ∧ QuickEnd.mobile f t (Keys.piece i c)=true)))).map
    fun i => Keys.dest (x.s.output i)

def unique : List Sq → List Sq
  | [] => []
  | t::ts =>
    let tail := unique ts
    if inside t && !tail.contains t then t::tail else tail

def demands (shown ps sub bl : List Sq) :=
  unique (shown ++ sub ++ ps.filter fun t =>
    decide ((t.1+1,t.2+1)∈bl ∨ (0<t.1 ∧ (t.1-1,t.2+1)∈bl)))

end Indexed

structure RushRows (x : Run) where
  f : Frame
  heq : x=Rapid.Sprint.terminal16 f
  shown : List Sq
  pawns : List Sq
  fronts : List Sq
  ok : shown=Indexed.emissions x f ∧ pawns=endpointPawns x ∧ fronts=tops x

@[noinline] def rushRows (f : Frame) : RushRows (Rapid.Sprint.terminal16 f) :=
  let x := Rapid.Sprint.terminal16 f
  let ps := endpointPawns x
  let fs := ps.filter fun u => decide (¬x.s.occ (ahead u))
  ⟨f,rfl,Indexed.emissions x f,ps,fs,⟨rfl,rfl,rfl⟩⟩

structure RushPlan (x : Run) (sub : List Sq) where
  r : RushRows x
  blocks : List Sq
  needs : List Sq
  mask : BitSearch.U
  ok : blocks=QuickEnd.blockers r.fronts sub ∧
       needs=Indexed.demands r.shown r.pawns sub blocks ∧ mask=boardMask blocks

variable {x : Run} {sub : List Sq}

@[noinline] def rushPlan (r : RushRows x) (sub : List Sq) : RushPlan x sub :=
  let bl := QuickEnd.blockers r.fronts sub
  ⟨r,bl,Indexed.demands r.shown r.pawns sub bl,boardMask bl,⟨rfl,rfl,rfl⟩⟩

@[noinline] def rushFeasible (p : RushPlan x sub) (k : Sq) (d u : Nat) :=
  let c : Int := BitSearch.pop (p.mask &&& low)
  let tax : Int := BitSearch.pop (p.mask &&& taxed)
  let bl := fun a => a ∈ p.blocks
  let ts := p.needs
  decide (c + x.s.d + max 0 (x.s.losses-x.s.w) ≤ 9) &&
    decide (c+d+tax≤9) &&
      decide (∀ t ∈ ts, ∀ a ∈ gap t k, ¬bl a) &&
      decide (c+tax+(ts.map (chargePin true k bl)).sum + d ≤ 9) &&
        let weak := c + 0 + (ts.map (chargePin false k bl)).sum
        decide (weak+x.s.d+max 0 (x.s.losses-x.s.w) ≤ 9 ∧
          u ≤ x.s.w ∧ weak+x.s.d+max 0 (x.s.losses-x.s.w+u) ≤ 9)

@[noinline] def rushFiling (p : RushPlan x sub) (n : Nat) (cs : Option Bool) (u : Nat) : Raw :=
  let ls := origins.map x.s.output
  (ls ++ [cm cs,(x.s.w:Int)-(18-(n:Int)), (boardMask p.needs).toNat,p.mask.toNat,
    x.s.d,(drops true ls:Int)-x.s.d,u]).toArray

end Chess.Generator.Scan.Sprint
