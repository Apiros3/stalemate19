import Std

/-! Standard chess move rules, starting with White. Files and ranks run from 0 to 7.
    Only histories from the initial position are used. Draw claims, repetition and
    the move clock are immaterial to this witness and can only shorten other games. -/
namespace Chess
abbrev Side := Bool
abbrev white : Side := true
abbrev black : Side := false
abbrev Sq := Nat × Nat
inductive Kind where
  | pawn | knight | bishop | rook | queen | king
  deriving DecidableEq, Repr
open Kind
abbrev Man := Side × Kind
abbrev Board := Sq → Option Man
structure Pos where
  board : Board
  turn : Side
  royal : Side → Sq
  rights : Side → Bool → Bool  -- second argument means short
  ep : Option Sq
structure Move where
  src : Sq
  dst : Sq
  promote : Kind := queen
  deriving Repr, DecidableEq

def files := List.range 8
def squares : List Sq := files.flatMap fun x => files.map fun y => (x,y)
def inside (s : Sq) := decide (s.1 < 8 ∧ s.2 < 8)
def back (c : Side) : Nat := if c then 0 else 7
def home (c : Side) : Nat := if c then 1 else 6
def front (c : Side) : Nat := if c then 2 else 5
def baseKind (x : Nat) : Kind :=
  if x = 0 ∨ x = 7 then rook else if x = 1 ∨ x = 6 then knight
  else if x = 2 ∨ x = 5 then bishop else if x = 3 then queen else king
def start : Pos where
  board := fun (x,y) => if x ≥ 8 then none else match y with
    | 0 => some (white,baseKind x)
    | 1 => some (white,pawn)
    | 6 => some (black,pawn)
    | 7 => some (black,baseKind x)
    | _ => none
  turn := white
  royal := fun c => (4,back c)
  rights := fun _ _ => true
  ep := none

def one (x y : Nat) := decide (x+1=y ∨ y+1=x)
def two (x y : Nat) := decide (x+2=y ∨ y+2=x)
def near (x y : Nat) := decide (x=y) || one x y
def nextRank (c : Side) (r s : Nat) := if c then decide (r+1=s) else decide (s+1=r)
def orth (s t : Sq) := decide (s.1 = t.1 ∨ s.2 = t.2)
def diag (s t : Sq) := decide (s.1 + s.2 = t.1 + t.2 ∨ s.1 + t.2 = t.1 + s.2)
def mid (a b x : Nat) : Prop := (a<x ∧ x<b) ∨ (b<x ∧ x<a)
instance (a b x : Nat) : Decidable (mid a b x) := by unfold mid; infer_instance

def between (s t u : Sq) := decide (
    (s.1=t.1 ∧ u.1=s.1 ∧ mid s.2 t.2 u.2) ∨
    (s.2=t.2 ∧ u.2=s.2 ∧ mid s.1 t.1 u.1) ∨
    (s.1+s.2=t.1+t.2 ∧ u.1+u.2=s.1+s.2 ∧ mid s.1 t.1 u.1) ∨
    (s.1+t.2=t.1+s.2 ∧ u.1+s.2=s.1+u.2 ∧ mid s.1 t.1 u.1))
def clear (b : Board) (s t : Sq) : Bool :=
  squares.all fun u => !(between s t u) || decide (b u = none)
def attacks (b : Board) (c : Side) (k : Kind) (s t : Sq) : Bool :=
  decide (s ≠ t) && match k with
  | pawn => nextRank c s.2 t.2 && one s.1 t.1
  | knight => (one s.1 t.1 && two s.2 t.2) || (two s.1 t.1 && one s.2 t.2)
  | bishop => diag s t && clear b s t
  | rook => orth s t && clear b s t
  | queen => (orth s t || diag s t) && clear b s t
  | king => near s.1 t.1 && near s.2 t.2

def attacked (b : Board) (c : Side) (s : Sq) : Bool :=
  squares.any fun a => match b a with
    | some (side,k) => decide (side ≠ c) && attacks b side k a s
    | none => false
def inCheck (p : Pos) := attacked p.board p.turn (p.royal p.turn)

def shift (b : Board) (s t : Sq) (man : Man) : Board :=
  fun u => if u=t then some man else if u=s then none else b u
def short (m : Move) := decide (m.dst.1=6)
def corner (c : Side) (sh : Bool) : Sq := (if sh then 7 else 0, back c)
def transit (c : Side) (sh : Bool) : Sq := (if sh then 5 else 3, back c)
def isCastle (k : Kind) (m : Move) :=
  decide (k=king) && two m.src.1 m.dst.1
def takeEP (p : Pos) (k : Kind) (m : Move) :=
  decide (k=pawn ∧ p.ep=some m.dst ∧ p.board m.dst=none ∧ m.src.1 ≠ m.dst.1 ∧ m.src.2=(if p.turn then 4 else 3))
def promotes (c : Side) (k : Kind) (t : Sq) :=
  decide (k=pawn ∧ t.2=back (!c))
def castleOK (p : Pos) (m : Move) : Bool :=
  let c := p.turn
  let sh := short m
  let a := corner c sh
  let u := transit c sh
  decide (m.src=(4,back c) ∧ m.dst=(if sh then 6 else 2,back c)) &&
    p.rights c sh && decide (p.board a = some (c,rook)) && clear p.board m.src a &&
    !(inCheck p) && !(attacked (shift p.board m.src u (c,king)) c u)
def pawnOK (p : Pos) (m : Move) :=
  let s := m.src
  let t := m.dst
  let c := p.turn
  if s.1=t.1 then
    decide (p.board t=none) && (nextRank c s.2 t.2 ||
    (decide (s.2 = home c ∧ p.board (s.1,front c) = none) &&
      nextRank c (front c) t.2))
  else
    nextRank c s.2 t.2 && one s.1 t.1 &&
    ((p.board t).isSome || (takeEP p pawn m &&
      decide (p.board (t.1,s.2) = some (!c,pawn))))
def pseudo (p : Pos) (k : Kind) (m : Move) : Bool :=
  if k=pawn then pawnOK p m
  else if isCastle k m then castleOK p m
  else attacks p.board p.turn k m.src m.dst

def after (p : Pos) (k : Kind) (m : Move) : Pos :=
  let c := p.turn
  let s := m.src
  let t := m.dst
  let b := shift p.board s t (c, if promotes c k t then m.promote else k)
  { board :=
      if isCastle k m then shift b (corner c (short m)) (transit c (short m)) (c,rook)
      else if takeEP p k m then fun u => if u=(t.1,s.2) then none else b u
      else b
    turn := !c
    royal := fun a => if a=c ∧ k=king then t else p.royal a
    rights := fun a sh => p.rights a sh &&
      decide (¬ (c=a ∧ k=king) ∧ s ≠ corner a sh ∧ t ≠ corner a sh)
    ep := if k=pawn ∧ two s.2 t.2 then some (s.1,front c) else none }

def canLand (p : Pos) (t : Sq) : Bool :=
  match p.board t with
  | none => true
  | some (a,k) => decide (a ≠ p.turn ∧ k ≠ king)
def allowed (p : Pos) (k : Kind) (m : Move) :=
  inside m.src && inside m.dst && decide (p.board m.src = some (p.turn,k)) &&
  canLand p m.dst &&
  (if promotes p.turn k m.dst then decide (m.promote ≠ pawn ∧ m.promote ≠ king)
    else decide (m.promote=queen)) && pseudo p k m &&
  !(attacked (after p k m).board p.turn ((after p k m).royal p.turn))

def move? (p : Pos) (m : Move) : Option Pos :=
  match p.board m.src with
  | some (_,k) => if allowed p k m then some (after p k m) else none
  | none => none

def play : Pos → List Move → Option Pos
  | p, [] => some p
  | p, m::ms => (move? p m).bind (fun q => play q ms)

def hasMove (p : Pos) :=
  squares.any fun s => match p.board s with
    | none => false
    | some (c,k) => decide (c=p.turn) && squares.any (fun t =>
      allowed p k ⟨s,t,queen⟩ ||
        (promotes c k t && [rook,bishop,knight].any (fun a => allowed p k ⟨s,t,a⟩)))

def stale (p : Pos) := !(inCheck p) && !(hasMove p)
def endsStale (ms : List Move) := ((play start ms).map stale).getD false
def possibleAt (n : Nat) : Prop := ∃ ms : List Move, ms.length=n ∧ endsStale ms=true

end Chess
