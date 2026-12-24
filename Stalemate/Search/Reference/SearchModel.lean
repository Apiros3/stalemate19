import Stalemate.Search.Reference.SearchGuard
import Stalemate.Bounds.Groups.Groups

/-! The state and decision procedure of the reference search. The side at the bottom is
    White. An identity is the initial square of a live man. For a missing White
    identity, Ledger.paid counts exactly the ordinary moves since birth. The
    castling rook is relocated without charge. -/
namespace Chess.Cpp
open Kind Ledger Groups

structure Potential where
  base : Int
  val : Kind → Sq → Nat

structure Config where
  tg : Targets
  homeSq : List Sq
  block : List Sq
  groups : List Group
  castle : Option Bool
  extra : Int
  pot : Potential

structure Node where
  p : Pos
  l : Labels
  w : Nat
  a : Nat
  pending : Option Bool
  doomed : Int
  slack : Int

def Node.rank (n : Node) := n.w + n.a

def live (p : Pos) := bits.filter (owns p white)
def missingLive (tg : Targets) (p : Pos) (l : Labels) :=
  (live p).filter fun s => (tg (l s).origin).isNone

def owed (r : Config) (n : Node) : Nat := (live n.p).length - r.homeSq.length

def asKind (p : Pos) (s : Sq) := ((p.board s).getD (white,king)).2

def canReach (n : Node) (lost : List Sq) (sp : Nat) (q : Sq) : Bool :=
  lost.any fun s =>
    let t := asKind n.p s
    decide (distance t s q ≤ sp) ||
    (decide (t=pawn) &&
       (decide (7 ≤ sp+s.2) ||
        decide (s=(q.1,q.2+1) ∧ n.p.ep=some q) ||
        decide (0<sp ∧ s.2=1 ∧ q=(s.1,s.2+1)))) ||
    n.pending.any fun sh => decide ((n.l s).origin = corner white sh)

def dNeed (r : Config) (n : Node) := need r.tg n.p n.l n.pending
def spare (n : Node) (d : Nat) := min (n.w-d) n.doomed.toNat

def masks (r : Config) (n : Node) (cap sp : Nat) :=
  let lost := missingLive r.tg n.p n.l
  tests n.p lost n.pending (canReach n lost sp) r.block r.groups n.a cap sp

def keep (tg : Targets) (l : Labels) (s : Sq) : Bool :=
  decide ((l s).origin.2 = 1) && (tg (l s).origin).any fun g => decide (g.kind=pawn)

def pay (n : Node) (k : Kind) (m : Move) : Nat :=
  let x := victim n.p k m
  if (n.p.board x).isSome then (n.l x).paid else 2

def forward (v : Kind → Sq → Nat) (p : Pos) (k : Kind) (m : Move) : Int :=
  (v (bornKind p k m) m.dst : Int) - v k m.src +
    if isCastle k m then
      (v rook (transit p.turn (short m)) : Int) - v rook (corner p.turn (short m))
    else 0

def discarded (r : Config) (n : Node) (k : Kind) (m : Move) : Nat :=
  let x := victim n.p k m
  if keep r.tg n.l m.src then 0
  else match n.p.board x with
  | some (_,u) => r.pot.val u x
  | none => 0

def change (r : Config) (n : Node) (k : Kind) (m : Move) : Int :=
  if n.p.turn then -(discarded r n k m : Int)
  else forward r.pot.val n.p k m - 1 - 2*(pay n k m : Int)

def advance (r : Config) (n : Node) (k : Kind) (m : Move) : Node where
  p := after n.p k m
  l := record 5 n.p n.l k m
  w := if n.p.turn then n.w-1 else n.w
  a := if n.p.turn then n.a else n.a-1
  pending := remaining n.pending n.p k m
  doomed := n.doomed - consumes r.tg n.p n.l k m
  slack := n.slack + change r n k m

def root (r : Config) (c : Side) (w a delta : Nat) : Node :=
  let h := (origins.filter fun i => (r.tg i).isNone).length
  let e := r.extra - delta
  let startValue := (a : Int) + 2*(2*((a : Int)-h)+e) - r.pot.base
  ⟨{start with turn := c},birth,w-delta,a,r.castle,e,startValue⟩

def timeLeft (n : Node) := if n.p.turn then decide (0<n.w) else decide (0<n.a)

def done (n : Node) (cap d : Nat) :=
  n.p.turn && decide (cap = 0) && decide (d = 0) && stale n.p

inductive View
  | reject
  | success
  | branch (ex sp : Nat) (t : Tests)

def inspect (r : Config) (n : Node) : View :=
  if n.slack < 0 then .reject else
  let d := dNeed r n
  if n.w < d ∨ n.doomed < 0 then .reject else
  let sp := spare n d
  let cap := owed r n
  if n.a < cap then .reject else
  if done n cap d then .success else
  if timeLeft n then
    let t := masks r n cap sp
    if t.pass n.a cap sp then .branch (n.w-d) sp t else .reject
  else .reject

/-- Source and destination in ascending bit order, Q,R,B,N on promotion.
    Castling moves are visited after ordinary moves, long then short. -/
def offers (p : Pos) : List Move :=
  bits.flatMap fun s =>
    if owns p p.turn s then
      bits.flatMap fun t =>
        let k := asKind p s
        let ps := if promotes p.turn k t then [queen,rook,bishop,knight] else [queen]
        ps.map fun pr => ⟨s,t,pr⟩
    else []

def admissible (r : Config) (n : Node) (ex sp : Nat) (t : Tests) (m : Move) : Bool :=
  let k := asKind n.p m.src
  sourceOK r.tg n.p n.l n.pending ex k m && t.dst n.p n.a sp m.dst &&
    canLand n.p m.dst && pseudo n.p k m &&
    stepOK r.tg n.p n.l n.pending ex sp k m &&
    decide (0 ≤ n.slack + change r n k m) && allowed n.p k m

def children (r : Config) (n : Node) (ex sp : Nat) (t : Tests) :=
  let xs := (offers n.p).filter (admissible r n ex sp t)
  let joint := fun (m : Move) => isCastle (asKind n.p m.src) m
  xs.filter (fun m => !joint m) ++ xs.filter joint

def child (r : Config) (n : Node) (m : Move) :=
  advance r n (asKind n.p m.src) m

structure Answer where
  found : Bool
  nodes : Nat
  deriving Repr

def visit (f : Move → Answer) : List Move → Answer
  | [] => ⟨false,0⟩
  | m::ms =>
    let first := f m
    if first.found then first else
    let rest := visit f ms
    ⟨rest.found,first.nodes+rest.nodes⟩

def addNode (x : Answer) : Answer := ⟨x.found, x.nodes+1⟩

/-- The no-cache pass without interruption. Fuel counts remaining plies.
    The terminal test is evaluated even when fuel is zero. -/
def solve (r : Config) : Nat → Node → Answer
  | fuel, n =>
    match inspect r n with
    | .reject => ⟨false, if n.slack < 0 then 0 else 1⟩
    | .success => ⟨true,1⟩
    | .branch ex sp t => match fuel with
      | 0 => ⟨false,1⟩
      | d+1 => addNode (visit (fun m => solve r d (child r n m)) (children r n ex sp t))
termination_by structural fuel => fuel

def search (r : Config) (n : Node) := solve r n.rank n

def orElseRun (x : Answer) (y : Unit → Answer) : Answer :=
  if x.found then x else
    let z := y ()
    ⟨z.found,x.nodes + z.nodes⟩

def run (r : Config) (plies : Nat) :=
  if plies = 18 then search r (root r white 9 9 0)
  else orElseRun (search r (root r black (plies/2) ((plies+1)/2)
            (if plies%2=0 then 1 else 0))) fun _ =>
        search r (root r white (plies/2) (plies/2) 0)
end Chess.Cpp
