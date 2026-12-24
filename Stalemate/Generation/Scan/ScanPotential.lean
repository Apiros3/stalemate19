import Stalemate.Search.Victims.VictimAudit
/-! Pure data producer corresponding to potential.h. Each task starts at
    its possible destinations. Reverse moves are charged to the destination.
    The assignment algorithm returns a proposed dual vector. Its correctness
    is not a premise of the minimum theorem, because the checker verifies
    the resulting charge and every relevant local inequality directly. -/
namespace Chess.Generator.Scan.Propose
open Chess.Cpp Kind Ledger Groups

abbrev Vector := Array Nat
abbrev Graph := Array (List (Nat × Nat))
def code (k : Kind) (s : Sq) := 64*pieceIndex k + index s

def incoming (f : Surface) (k : Kind) (t : Sq) : List (Nat × Nat) := Id.run do
  if f.wall t then return []
  let mut arcs := []
  if k==rook then
    if t==(3,7) then arcs := (code rook (0,7),0)::arcs
    if t==(5,7) then arcs := (code rook (7,7),0)::arcs
  if k != king && k != pawn && t.2 == 0 then arcs := (code pawn t,0)::arcs
  for s in squares do
    if Routes.shape k s t && permit f k s t then
      arcs := (code k s,toll f k ⟨s,t,queen⟩)::arcs
  return arcs

def graph (f : Surface) : Graph := Id.run do
  let mut a := #[]
  for k in [rook,knight,bishop,queen,king,pawn] do
    for t in bits do a := a.push (incoming f k t)
  return a

def allStarts (f : Surface) (targets : List Sq) (what : Option Kind) (offer : Bool) :=
  Routes.kinds.flatMap fun k =>
    if (what=none ∨ what=some k ∨ k=queen) ∧ (offer=false ∨ k≠king) then
      (targets.filter fun t => !f.wall t).map (code k)
    else []

def task (g : Graph) (starts : List Nat) : Vector := Id.run do
  let mut dist := Array.replicate 384 62
  let mut queue := (Array.replicate 62 ([] : List Nat)).setIfInBounds 0 starts
  for d in [:62] do
    -- The only zero-toll edges are the rook relocation and a promotion.
    -- Three passes suffice even if both are chained.
    for _ in [:3] do
      let pending := queue[d]?.getD []
      if pending.isEmpty then break
      queue := queue.setIfInBounds d []
      for t in pending do
        if dist[t]?.getD 62 > d then
          dist := dist.setIfInBounds t d
          for (s,fee) in g[t]?.getD [] do
            let cost := d+fee
            if cost < dist[s]?.getD 62 then
              queue := queue.modify cost (s :: ·)
  return dist

def keys (r : Config) : List OfferKey :=
  let xs := origins.flatMap fun i =>
    let order := if i.1 < ((r.tg i).getD ⟨(0,0),pawn⟩).square.1 then files else files.reverse
    (order.map fun j => (i,j)).filter (crossed r)
  xs.take (16-r.groups.length)

def prices (f : Surface) (r : Config) : Array Vector := Id.run do
  let g := graph f
  let mut a := #[]
  for h in r.groups do a := a.push (task g (allStarts f h.opt h.kind false))
  for x in keys r do
    a := a.push (task g (allStarts f (bits.filter (interval r x)) none true))
  return a

def beginAt (j : Nat) :=
  let i := j-1
  code (if i<8 then baseKind i else pawn) (i%8,7-i/8)

def homeCost (mt : Array Vector) (h j : Nat) : Int :=
  ((mt[h-1]?.getD #[])[beginAt j]?.getD 62 : Nat)

/-- Rectangular Hungarian algorithm, one augmentation per task. Slots are
    numbered 1 through 16. Index 0 represents the new row in each round. -/
def dual (mt : Array Vector) : Vector := Id.run do
  let mut u := Array.replicate 17 (0:Int)
  let mut v := Array.replicate 17 (0:Int)
  let mut parent := Array.replicate 17 0
  let mut assigned := Array.replicate 17 0
  for i in [1:min mt.size 16 + 1] do
    assigned := assigned.setIfInBounds 0 i
    let mut j := 0
    let mut lowest := Array.replicate 17 (10000:Int)
    let mut used := Array.replicate 17 false
    for _ in [:17] do
      used := used.setIfInBounds j true
      let h := assigned[j]!
      let mut delta : Int := 100000
      let mut next := 0
      for k in [1:17] do
        unless used[k]! do
          let z := homeCost mt h k - u[h]! - v[k]!
          if z < lowest[k]! then
            lowest := lowest.setIfInBounds k z
            parent := parent.setIfInBounds k j
          if lowest[k]! < delta then
            delta := lowest[k]!
            next := k
      for k in [:17] do
        if used[k]! then
          u := u.modify assigned[k]! (·+delta)
          v := v.modify k (·-delta)
        else lowest := lowest.modify k (·-delta)
      j := next
      if assigned[j]! == 0 then break
    for _ in [:17] do
      if j == 0 then break
      let k := parent[j]!
      assigned := assigned.setIfInBounds j assigned[k]!
      j := k
  return (u.extract 1 (mt.size+1)).map Int.toNat

def values (mt : Array Vector) (u : Vector) : Vector := Id.run do
  let mut val := Array.replicate 384 0
  for i in [:u.size] do
    let p := mt[i]?.getD #[]
    let bid := u[i]!
    for j in [:384] do
      let weight := bid - p[j]?.getD 62
      val := val.modify j (max weight)
  return val

structure Sheet where
  potential : Potential
  bids : Bids

def blank : Potential := ⟨9999,fun _ _ => 0⟩
def build (row : Raw) (out : Nat × Surface) : Sheet := Id.run do
  if (out.1:Int) > getF row 17 then
    return ⟨blank,⟨fun _ => 0,[],fun _ => 0⟩⟩
  let r := fromInput row blank
  let mt := prices out.2 r
  let u := dual mt
  let val := values mt u
  let mut base : Int := u.toList.sum
  for j in [1:17] do base := base - val[beginAt j]?.getD 0
  let ks := keys r
  return ⟨⟨base,fun k t => val[code k t]?.getD 0⟩,
    ⟨fun g => u[r.groups.idxOf g]?.getD 0,ks,fun x => u[r.groups.length+ks.idxOf x]?.getD 0⟩⟩

def sheet (row : Raw) := build row (Victim.Exec.evaluateRow row)
def pot (row : Raw) := (sheet row).potential
def bids (row : Raw) := (sheet row).bids
end Chess.Generator.Scan.Propose
