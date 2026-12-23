import Std

/-! Lean bitboards for the recursive search in search.cpp. Positions use
    a1 = bit 0. The type order is R N B Q K P. A missing square is 64. -/
namespace BitSearch
abbrev U := UInt64
abbrev A := Array UInt64
@[inline] def sq (i : Nat) : U := 1 <<< i.toUInt64
@[inline] def pop (a : U) : Nat :=
  let b : U := a - ((a >>> 1) &&& (0x5555555555555555 : U))
  let c : U := (b &&& (0x3333333333333333 : U)) + ((b >>> 2) &&& (0x3333333333333333 : U))
  ((((c + (c >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : U)) * (0x0101010101010101 : U)) >>> 56).toNat
@[inline] def lsb (a : U) := pop ((a &&& (0-a)) - 1)
@[inline] def eraseLow (a : U) := a &&& (a-1)
structure Mask where
  val : U

@[specialize] def foldBits {α : Type} {m : Type → Type} [Monad m]
    (act : Nat → α → m (ForInStep α)) : Nat → U → α → m α
  | 0, _, acc => pure acc
  | fuel+1, x, acc => do
    if x == 0 then return acc
    match ← act (lsb x) acc with
    | .done y => return y
    | .yield y => foldBits act fuel (eraseLow x) y
instance {m : Type → Type} [Monad m] : ForIn m Mask Nat where
  forIn xs acc act := foldBits act 64 xs.val acc

def tp (i : Nat) := if i≥8 then 5 else #[0,1,2,3,4,2,1,0][i]!
@[inline] def rank (s : Nat) := s / 8
@[inline] def file (s : Nat) := s % 8

structure Geo where
  go : A
  take : A
  between : A
  beyond : A
  dist : ByteArray
  crc : Array UInt32

/-- The CRC update is linear in the bytes. Precompute the contribution of
    each position or the encoded missing value at each offset. -/
def crcTable : Array UInt32 := Id.run do
  let mut tab := Array.replicate (32*65) (0 : UInt32)
  for x in [:65] do
    let mut v : UInt32 := if x == 64 then 255 else x.toUInt32
    for j in [:32] do
      for _ in [:8] do
        v := (v >>> 1) ^^^ (if v &&& 1 != 0 then 0x82f63b78 else 0)
      tab := tab.set! ((31-j)*65+x) v
  return tab

def geometry : Geo := Id.run do
  let mut go := Array.replicate 448 (0:U)
  let mut take := Array.replicate 128 (0:U)
  let mut bet := Array.replicate 4096 (0:U)
  let mut bey := bet
  for a in [:64] do
    for b in [:64] do
      if a == b then continue
      let x := (Int.ofNat (file a) - file b).natAbs
      let y := (Int.ofNat (rank a) - rank b).natAbs
      let d := max x y
      let orth := x*y == 0
      let diag := x == y
      for k in [:5] do
        let ok := match k with
          | 0 => orth
          | 1 => x*y == 2
          | 2 => diag
          | 3 => orth || diag
          | _ => d == 1
        if ok then
          let i := k*64+a
          go := go.set! i (go[i]! ||| sq b)
      for c in [:2] do
        let step := if c==0 then rank b == rank a + 1 else rank a == rank b + 1
        let two := if c==0 then rank a == 1 && rank b == 3 else rank a == 6 && rank b == 4
        if x == 1 && step then take := take.set! (64*c+a) (take[64*c+a]! ||| sq b)
        if x == 0 && (step || two) then
          let i := (5+c)*64+a
          go := go.set! i (go[i]! ||| sq b)
      if orth || diag then
        let dx := ((file b:Int)-file a) / d
        let dy := ((rank b:Int)-rank a) / d
        let mut pre : U := 0
        let mut post : U := 0
        for i in [1:8] do
          let f := file a + dx*i
          let r := rank a + dy*i
          if f<0 || f≥8 || r<0 || r≥8 then break
          let bit := sq (r.toNat*8+f.toNat)
          if i < d then pre := pre ||| bit
          if i > d then post := post ||| bit
        bet := bet.set! (64*a+b) pre
        bey := bey.set! (64*a+b) post
  let mut dist := ByteArray.empty
  for k in [:6] do
    for a in [:64] do
      let mut row := Array.replicate 64 (99:UInt8)
      let mut front := sq a
      let mut seen := front
      row := row.set! a 0
      for n in [1:9] do
        let mut fresh : U := 0
        for s in Mask.mk front do
          fresh := fresh ||| go[k*64+s]!
          if k == 5 then fresh := fresh ||| take[s]!
        front := fresh &&& (~~~seen)
        if front == 0 then break
        seen := seen ||| front
        for t in Mask.mk front do row := row.set! t n.toUInt8
      for d in row do dist := dist.push d
  return ⟨go,take,bet,bey,dist,crcTable⟩

@[inline] def distance (g : Geo) (k a b : Nat) :=
  g.dist[k*4096+a*64+b]!.toNat

structure Group where
  opts : U
  kind : Nat
  deriving Inhabited
structure Config where
  g : Geo
  tar : Array Nat
  kind : Array Nat
  prices : ByteArray
  cm : Nat
  extra : Int
  missing : U
  home : U
  block : U
  groups : Array Group
  base : Int
  values : Array Int

def setup (g : Geo) (xs : Array Int) : Config := Id.run do
  let mut tar := #[]
  let mut kind := #[]
  let mut miss : U := 0
  let mut home : U := 0
  let mut prices := ByteArray.empty
  for i in [:16] do
    let x := xs[4+i]!
    let z := if x<0 then 64 else x.toNat%64
    let k := if x≥64 then x.toNat/64-1 else tp i
    tar := tar.push z
    kind := kind.push k
    if z == 64 then miss := miss ||| sq i else home := home ||| sq z
    for s in [:64] do
      let mut d := 0
      if z < 64 then
        if x<64 then d := distance g k s z
        else
          d := 99
          for a in [56:64] do d := min d (distance g 5 s a + distance g k a z)
      prices := prices.push d.toUInt8
  let king := tar[4]!
  let pins := xs[22]!.toNat.toUInt64
  let mut block := xs[23]!.toNat.toUInt64
  if block == 0 && pins == 0 then
    for i in [8:16] do
      let p := tar[i]!
      if p == 64 || kind[i]! != 5 || (home &&& sq (p+8)) != 0 then continue
      let ray := g.beyond[king*64+p]!
      if file king != file p && (ray &&& (~~~home)) != 0 && (g.between[king*64+p]! &&& home) == 0 then
        let d := max ((file king:Int)-file p).natAbs ((rank king:Int)-rank p).natAbs
        let z := (p:Int) + ((p:Int)-king) / d
        if (home &&& sq z.toNat) == 0 then continue
      block := block ||| sq (p+8)
  let mut groups : Array Group := #[]
  for i in Mask.mk block do groups := groups.push ⟨sq i,6⟩
  for i in Mask.mk pins do
    let mut ray := g.beyond[king*64+i]!
    for q in Mask.mk (ray &&& home) do
      ray := ray &&& (~~~(sq q ||| g.beyond[king*64+q]!))
    if ray &&& block != 0 then continue
    groups := groups.push ⟨ray,if file king == file i || rank king == rank i then 0 else 2⟩
  return ⟨g,tar,kind,prices,xs[20]!.toNat,xs[21]!-xs[26]!,miss,home,block,groups,
    xs[27]!, xs.extract 28 412⟩
end BitSearch
