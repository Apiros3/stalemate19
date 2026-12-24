import Stalemate.Bounds.Ledger.Ledger

/-! The group filtering part of Solver::solve and its destination masks.
    The normalized bottom side is White. A list of squares represents a set.
    The original program visits the bits by ascending square number. -/
namespace Chess.Groups
open Kind

structure Group where
  opt : List Sq
  kind : Option Kind
  deriving DecidableEq, Repr

structure Tests where
  req : List Sq
  free : Nat
  ngr : Nat
  nextra : Nat
  needsmove : List Sq
  groupdest : List Sq
  victims : List Sq
  deriving DecidableEq, Repr

def bits := files.flatMap fun y => files.map fun x => (x,y)

/-- Beyond the pinned man, stopping before the first home occupant. -/
def ray (k : Sq) (home : List Sq) (i : Sq) : List Sq :=
  bits.filter fun q => between k q i &&
    !(home.any fun w => decide (w=q) || (between k q w && between k w i))

def pinGroup (k : Sq) (home : List Sq) (i : Sq) : Group :=
  ⟨ray k home i, some (if orth k i then rook else bishop)⟩

def single (s : Sq) : Group := ⟨[s],none⟩

/-- A blocker on a pin ray lets the search omit that ray as a separate
    obligation. The caller supplies the calculated block mask when the
    original setup received no pin and no blocker masks. -/
def fromMasks (k : Sq) (home block pins : List Sq) : List Group :=
  block.map single ++ ((pins.map (pinGroup k home)).filter fun g =>
    !g.opt.any block.contains)

def owns (p : Pos) (c : Side) (s : Sq) :=
  (p.board s).any (fun u => u.1 == c)

def rookCredit (p : Pos) (s : Sq) :=
  (p.rights black false || p.rights black true) &&
  (decide (s=transit black false) || decide (s=transit black true))

def fixed (p : Pos) (kind : Option Kind) (s : Sq) : Bool :=
  (p.board s).any (fun u => u.1 == black &&
      (kind.isNone || kind == some u.2 || u.2 == queen))

def standing (p : Pos) (kind : Option Kind) (s : Sq) :=
  fixed p kind s || (kind != some bishop && rookCredit p s)

def unmet (p : Pos) (groups : List Group) :=
  groups.filter fun g => !g.opt.any (standing p g.kind)

def victimMask (p : Pos) (missingLive : List Sq) (pending : Option Bool) :=
  missingLive ++ (pending.map (transit white)).toList ++
   (if p.turn=black then p.ep.toList else [])

def uncovered (victims : List Sq) (gs : List Group) :=
  gs.filter fun g => !g.opt.any victims.contains

def required (p : Pos) (block : List Sq) :=
  block.filter fun s => !(standing p none s)

def needs (canReach : Sq → Bool) (free : Nat) (req : List Sq) :=
  if free ≤ req.length then req.filter (fun q => !canReach q) else []

def tests (p : Pos) (missingLive : List Sq) (pending : Option Bool)
    (canReach : Sq → Bool) (block : List Sq) (groups : List Group)
    (a captures sp : Nat) : Tests :=
  let req := required p block
  let free := a-captures
  let victims := victimMask p missingLive pending
  let gs := unmet p groups
  let extras := uncovered victims gs
  let _ := sp
  ⟨req, free, gs.length, extras.length, needs canReach free req, gs.flatMap Group.opt, victims⟩

def Tests.pass (t : Tests) (a captures sp : Nat) :=
  decide (captures ≤ a ∧ t.req.length ≤ a ∧ t.ngr ≤ a ∧
    t.nextra ≤ sp+t.free ∧ t.needsmove.length ≤ t.free)

def Tests.dst (t : Tests) (p : Pos) (a sp : Nat) (s : Sq) :=
  p.turn == white ||
    ((decide (t.free ≠ t.needsmove.length) || owns p white s || t.needsmove.contains s ||
       decide (p.ep = some s)) &&
     (decide (t.ngr ≠ a) || t.groupdest.contains s) &&
     (decide (t.nextra ≠ sp+t.free) || t.groupdest.contains s || t.victims.contains s))

end Chess.Groups
