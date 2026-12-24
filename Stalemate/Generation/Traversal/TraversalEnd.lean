import Stalemate.Generation.Fees.FrameEndChecks
import Stalemate.Generation.Frames.FrameWalk

/-! Endpoint tests using the officer recursion's occupancy and candidate masks.
    Avoid the 64-square destination cache on rejected frames. -/
namespace Chess.Generator.Scan.Rapid
open Chess.Kind Chess.Ledger Chess.Endpoint Chess.Reconstruct Chess.Cpp Chess.Generator.Cpp BitSearch.Fast
open scoped Run
namespace QuickEnd

def area (z : Kind) (t : Sq) :=
  boardMask (squares.filter fun s => decide (Nearby z t s))

def moves (z : Kind) : Victim.Exec.Box BitSearch.U :=
  match z with
  | .knight => Victim.Exec.cache (area .knight)
  | .rook => Victim.Exec.cache (area .rook)
  | .bishop => Victim.Exec.cache (area .bishop)
  | .queen => Victim.Exec.cache (area .queen)
  | .pawn => Victim.Exec.cache (area .pawn)
  | .king => Victim.Exec.cache (area .king)

variable (f : Frame) (k : Sq)

def mobile (t : Sq) (z : Kind) :=
  decide (((moves z).run t &&& (~~~f.occ)) ≠ 0)

def off :=
  f.maybe == 0 || officers.all fun i =>
    let c := f.x.s.output i
    let t := Keys.dest c
    !(0 ≤ c && bit f.maybe (index t) && mobile f t (baseKind i.1)) || escapeRay f.occ k t

def fields := pawns.map fun i => (i, f.x.s.output i)

def prom (xs : List (Sq × Int)) :=
  xs.all fun (i,c) =>
    let t := Keys.dest c
    let z := Keys.piece i c
    !(64 ≤ c && mobile f t z) || ignoredAt f.occ k t z

def ordinary (xs : List (Sq × Int)) :=
  (xs.filter fun p => decide (0≤p.2 ∧ p.2<64)).map fun p => Keys.dest p.2

def fronts (xs : List Sq) := xs.filter fun t => decide (¬f.x.s.occ (ahead t))

def optional (ts : List Sq) :=
  ts.filter fun t => decide (t.1≠k.1) && escapeRay f.occ k t

def blockers (ts sub : List Sq) :=
  (ts.filter fun t => decide (t∉sub)).map ahead

def safe (xs ls : List Sq) :=
  xs.all fun t =>
    !((t.1+1,t.2+1) ∈ ls || (0<t.1 && (t.1-1,t.2+1)∈ls)) || escapeRay f.occ k t

def compact (ts : List Sq) :=
  if ts.isEmpty then [] else squares.filter fun t => decide (t∈ts)

def fits (ls : List Sq) :=
  let mask := boardMask ls
  let cap : Int := BitSearch.pop (mask &&& low)
  let tax : Int := BitSearch.pop (mask &&& taxed)
  decide (cap + f.x.s.d + max 0 (f.x.s.losses-f.x.s.w) ≤ 9 ∧ cap + f.x.s.d + tax ≤ 9)

@[noinline] def after (xs : List Sq) :=
  let ts := fronts f xs
  let ss := optional f k ts
  let ls := blockers ts ss
  if fits f ls && safe f k xs ls then
    if ss.isEmpty then [[]] else
    (Endpos.subsets (compact ss)).filter fun sub =>
      safe f k xs (blockers ts sub)
  else []

end QuickEnd
open QuickEnd

@[noinline] def fastFrameEnd (f : Frame) (k : Sq) :=
  if decide (f.x.s.losses < 9 ∧ f.x.s.losses + f.cap + f.x.s.d - f.x.s.w ≤ 9) && off f k then
    let xs := fields f
    if prom f k xs then QuickEnd.after f k (ordinary xs) else []
  else []
end Chess.Generator.Scan.Rapid
