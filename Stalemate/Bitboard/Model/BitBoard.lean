import Stalemate.Bitboard.Model.BitGeometry
namespace BitSearch

/-- idx[0..63] holds the occupant, [64..95] the square for each man,
    [96..127] its current kind, and [128..143] the White victim counters.
    Captured men have square 64 and their counter is reset. -/
structure Board where
  idx : ByteArray
  w : U
  b : U
  ro : U
  kn : U
  bi : U
  qu : U
  ki : U
  pa : U
  flags : Nat
  ep : Nat
  deriving Inhabited

@[inline] def Board.who (b : Board) (s : Nat) := b.idx[s]!.toNat
@[inline] def Board.pos (b : Board) (i : Nat) := b.idx[64+i]!.toNat
@[inline] def Board.kind (b : Board) (i : Nat) := b.idx[96+i]!.toNat
@[inline] def Board.paid (b : Board) (i : Nat) := b.idx[128+i]!.toNat
@[inline] def Board.ours (b : Board) (c : Nat) := if c==0 then b.w else b.b
@[inline] def Board.epBit (b : Board) : U := if b.ep==64 then 0 else sq b.ep

def init : Board := Id.run do
  let mut xs := ByteArray.empty
  for _ in [:64] do xs := xs.push 32
  for i in [:32] do
    let s := if i < 16 then i else (i-16) ^^^ 56
    xs := (xs.set! s i.toUInt8).push s.toUInt8
  for i in [:32] do xs := xs.push (tp (i%16)).toUInt8
  for _ in [:16] do xs := xs.push 0
  return ⟨xs,65535,0xffff000000000000,0x8100000000000081,0x4200000000000042,
    0x2400000000000024,0x0800000000000008,0x1000000000000010,0x00ff00000000ff00,15,64⟩

@[inline] def Board.toggle (b : Board) (k : Nat) (bits : U) : Board :=
  match k with
  | 0 => {b with ro := b.ro ^^^ bits}
  | 1 => {b with kn := b.kn ^^^ bits}
  | 2 => {b with bi := b.bi ^^^ bits}
  | 3 => {b with qu := b.qu ^^^ bits}
  | 4 => {b with ki := b.ki ^^^ bits}
  | _ => {b with pa := b.pa ^^^ bits}

structure Move where
  id : Nat
  dst : Nat
  cap : Nat
  pr : Nat := 6
  castle : Nat := 32
  deriving Inhabited

@[inline] def remRights (mask i : Nat) :=
  match i with
  | 0 => mask &&& 14
  | 4 => mask &&& 12
  | 7 => mask &&& 13
  | 16 => mask &&& 11
  | 20 => mask &&& 3
  | 23 => mask &&& 7
  | _ => mask

@[inline] def rookTo (t : Nat) := if file t==2 then t+1 else t-1

def Board.make (b : Board) (m : Move) (consume : Nat) : Board := Id.run do
  let i := m.id
  let src := b.pos i
  let dst := m.dst
  let k := b.kind i
  let mask := sq src ||| sq dst
  let mut u := b
  let mut xs := b.idx
  let mut w := b.w
  let mut bl := b.b
  if m.cap < 32 then
    let s := b.pos m.cap
    xs := (xs.set! (64+m.cap) 64).set! s 32
    if m.cap < 16 then
      w := w ^^^ sq s
      xs := xs.set! (128+m.cap) 0
    else bl := bl ^^^ sq s
    u := u.toggle (b.kind m.cap) (sq s)
  xs := ((xs.set! src 32).set! dst i.toUInt8).set! (64+i) dst.toUInt8
  if consume == 1 then xs := xs.set! (128+i) (xs[128+i]! + 1)
  if i < 16 then w := w ^^^ mask else bl := bl ^^^ mask
  if m.pr < 6 then
    xs := xs.set! (96+i) m.pr.toUInt8
    u := (u.toggle k (sq src)).toggle m.pr (sq dst)
  else u := u.toggle k mask
  if m.castle < 32 then
    let p := b.pos m.castle
    let q := rookTo dst
    let t := sq p ||| sq q
    u := u.toggle 0 t
    if i < 16 then w := w ^^^ t else bl := bl ^^^ t
    xs := ((xs.set! p 32).set! q m.castle.toUInt8).set! (64+m.castle) q.toUInt8
  let ep := if k==5 && (src+16==dst || dst+16==src) then (src+dst)/2 else 64
  return {u with idx:=xs, w:=w, b:=bl, flags:=remRights (remRights b.flags i) m.cap, ep:=ep}

def Board.attacked (b : Board) (g : Geo) (s c : Nat) : Bool := Id.run do
  let enemies := b.ours (1-c)
  let pawns := g.take[c*64+s]! &&& b.pa
  let close := pawns ||| (g.go[64+s]! &&& b.kn) ||| (g.go[256+s]! &&& b.ki)
  if close &&& enemies != 0 then return true
  let rays := (g.go[s]! &&& (b.ro ||| b.qu)) ||| (g.go[128+s]! &&& (b.bi ||| b.qu))
  for a in Mask.mk (rays &&& enemies) do
    if g.between[a*64+s]! &&& (b.w ||| b.b) == 0 then return true
  return false

@[inline] def Board.check (b : Board) (g : Geo) (c : Nat) :=
  b.attacked g (b.pos (c*16+4)) c

/-- Ascending source and target, Q/R/B/N promotions, long then short castles. -/
def Board.gen (b : Board) (g : Geo) (c : Nat) (src dst : U) : Array Move := Id.run do
  let own := b.ours c
  let opp := b.ours (1-c)
  let occ := own ||| opp
  let allowed := dst &&& (~~~(own ||| b.ki))
  let mut out := #[]
  for a in Mask.mk (own &&& src) do
    let i := b.who a
    let k := b.kind i
    let cand := if k==5 then
        (g.go[(5+c)*64+a]! &&& (~~~occ)) ||| (g.take[c*64+a]! &&& (opp ||| b.epBit))
      else g.go[k*64+a]!
    for t in Mask.mk (cand &&& allowed) do
      if g.between[a*64+t]! &&& occ != 0 then continue
      let cap := b.who (if k==5 && t==b.ep then t ^^^ 8 else t)
      if k==5 && (t<8 || t≥56) then
        for pr in [3,0,2,1] do out := out.push ⟨i,t,cap,pr,32⟩
      else out := out.push ⟨i,t,cap,6,32⟩
  if b.flags &&& (3 <<< (2*c)) != 0 && src &&& own &&& b.ki != 0 then
    let king := 4+16*c
    let fromSq := b.pos king
    for j in [:2] do
      if b.flags &&& (1 <<< (j+2*c)) == 0 then continue
      let rook := 7*j+16*c
      let t := if j==0 then fromSq-2 else fromSq+2
      if dst &&& sq t != 0 && g.between[fromSq*64+b.pos rook]! &&& occ == 0 &&
         !b.check g c && !b.attacked g ((fromSq+t)/2) c then
        out := out.push ⟨king,t,32,6,rook⟩
  return out

def Board.canMove (b : Board) (g : Geo) (c : Nat) : Bool := Id.run do
  for m in b.gen g c (~~~0) (~~~0) do
    if !(b.make m 0).check g c then return true
  return false

end BitSearch
