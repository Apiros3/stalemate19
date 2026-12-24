import Stalemate.Bitboard.Model.BitBoard
namespace BitSearch

@[inline] def Config.cost (r : Config) (b : Board) (i a : Nat) : Nat :=
  if r.tar[i]! == 64 then 0 else if a == 64 then 99
  else if i≥8 && b.kind i  !=  5 then
    if b.kind i == r.kind[i]! then distance r.g (b.kind i) a r.tar[i]! else 99
  else r.prices[64*i+a]!.toNat

def need (r : Config) (b : Board) (pending : Bool) : Nat := Id.run do
  let mut d := pending.toNat
  if pending && b.flags &&& (if r.cm==1 then 2 else 1) == 0 then return 99
  for i in [:16] do
    if r.tar[i]! == 64 then continue
    let mut a := b.pos i
    if pending then
      if i==4 then a := if r.cm==1 then 6 else 2
      else if i==(if r.cm==1 then 7 else 0) then a := if r.cm==1 then 5 else 3
      else if a<64 && (sq a &&& (if r.cm==1 then 96 else 14))  !=  0 && a == r.tar[i]! then
        d := d+2
    d := d+r.cost b i a
  return d

def reachable (r : Config) (b : Board) (q sp : Nat) (pending : Bool) : Bool := Id.run do
  for i in Mask.mk r.missing do
    let s := b.pos i
    if s==64 then continue
    let k := b.kind i
    if distance r.g k s q ≤ sp || (k == 5 && (sp ≥ 7-rank s || (q+8==s && b.ep==q)
      || (sp != 0 && rank s==1 && q==s+8))) ||
      (pending && i==(if r.cm==1 then 7 else 0)) then return true
  return false

structure Entry where
  bytes : ByteArray
  flags : Nat
  deriving Inhabited
abbrev Cache := Array (Option Entry)
structure Acc where
  status : Nat
  count : Nat
  tab : Cache
  deriving Inhabited

/-- Both arrays contain the complete fixed-length 144-byte layout.
    The occupant map is determined by the 32 identity positions. -/
def samePosition (old fresh : ByteArray) : Bool := Id.run do
  for i in [64:144] do
    if old[i]! != fresh[i]! then return false
  return true

def visit (g : Geo) (b : Board) (w a : Nat) (pending : Bool) (dom slack : Nat)
    (count : Nat) (tab : Cache) : Acc := Id.run do
  let mut hash : UInt32 := 0
  for i in [:32] do hash := hash ^^^ g.crc[65*i+b.pos i]!
  let x := (hash &&& 32767).toNat
  let flags := (slack <<< 24) ||| (dom <<< 20) ||| (w <<< 16) ||| (a <<< 12) |||
    (pending.toNat <<< 10) ||| (b.flags <<< 6) ||| (if b.ep==64 then 0 else b.ep)
  if let some old := tab[x]! then
    if old.flags == flags && samePosition old.bytes b.idx then return ⟨3,count,tab⟩
  return ⟨0,count,tab.set! x (some ⟨b.idx,flags⟩)⟩

structure Run where
  r : Config
  cache : Bool
  cutoff : Nat

@[inline] def Config.value (r : Config) (k s : Nat) : Int :=
  r.values[k*64+s]!

def go (opt : Run) : Nat → Board → Nat → Nat → Nat → Nat → Bool → Int → Int → Acc → Acc
  | fuel,b,c,w,a,depth,pending,doomed,slack,acc => Id.run do
    if slack < 0 then return acc
    if opt.cutoff  !=  0 && acc.count ≥ opt.cutoff then return {acc with status:=2}
    let r := opt.r
    let mut result := {acc with count:=acc.count+1}
    let d := need r b pending
    if w < d || doomed < 0 then return result
    let ex := w-d
    let sp := min ex doomed.toNat
    let caps := pop b.w - pop r.home
    if caps > a then return result
    if c==0 && caps==0 && d==0 && !b.check r.g 0 && !b.canMove r.g 0 then
      return {result with status:=1}
    if (c==0 && w==0) || (c==1 && a==0) then return result
    let rights : U := if b.flags &&& 12  !=  0 then 0x2800000000000000 else 0
    let req := r.block &&& (~~~(b.b ||| rights))
    let countReq := pop req
    if countReq > a then return result
    let free := a-caps
    let mut victims : U := 0
    for i in Mask.mk r.missing do
      let s := b.pos i
      if s  !=  64 then victims := victims ||| sq s
    if pending then victims := victims ||| sq (if r.cm==1 then 5 else 3)
    if c==1 then victims := victims ||| b.epBit
    let mut dests : U := 0
    let mut ngr := 0
    let mut extra := 0
    for g in r.groups do
      let standing := match g.kind with
        | 2 => (b.bi ||| b.qu) &&& b.b
        | 0 => ((b.ro ||| b.qu) &&& b.b) ||| rights
        | _ => b.b ||| rights
      if g.opts &&& standing  !=  0 then continue
      ngr := ngr+1
      dests := dests ||| g.opts
      if g.opts &&& victims == 0 then extra := extra+1
    if ngr>a || extra>sp+free then return result
    if opt.cache && depth≥4 && c==0 && slack≤255 && doomed≤15 then
      result := visit r.g b w a pending doomed.toNat slack.toNat result.count result.tab
      if result.status==3 then return {result with status:=0}
    let mut must : U := 0
    if free ≤ countReq then
      for q in Mask.mk req do
        if !reachable r b q sp pending then must := must ||| sq q
      if pop must > free then return result
    let mut src : U := ~~~0
    let mut dst : U := ~~~0
    if c==1 then
      if free == pop must then dst := b.w ||| must ||| b.epBit
      if ngr == a then dst := dst &&& dests
      if extra == sp+free then dst := dst &&& (dests ||| victims)
    else if ex==0 && !pending then
      src := 0
      for i in [:16] do
        if r.tar[i]!  !=  64 && r.cost b i (b.pos i) > 0 then src := src ||| sq (b.pos i)
    match fuel with
    | 0 => return result
    | more+1 =>
      for m in b.gen r.g c src dst do
        let i := m.id
        let fromSq := b.pos i
        let k := b.kind i
        let mut pay := 0
        let mut next := slack
        if c==0 then
          if m.castle != 32 then
            if !pending || m.castle  !=  (if r.cm==1 then 7 else 0) then continue
          else
            if pending && (i==4 || i==(if r.cm==1 then 7 else 0)) then continue
            if m.pr != 6 && r.tar[i]!  !=  64 && m.pr != r.kind[i]! then continue
            if r.tar[i]! == 64 then
              if sp==0 then continue
              pay := 1
            else if (!pending || fromSq  !=  r.tar[i]!) &&
                r.cost b i m.dst + 1 > r.cost b i fromSq + ex then continue
          if m.cap<32 && (i<8 || r.kind[i]!  !=  5 || r.tar[i]! == 64) then
            next := next-r.value (b.kind m.cap) (b.pos m.cap)
        else
          if m.cap<32 && r.tar[m.cap]!  !=  64 then continue
          let charge := if m.cap==32 then 2 else b.paid m.cap
          next := next+r.value (if m.pr==6 then k else m.pr) m.dst -
            r.value k fromSq - 1 - 2*(charge:Int)
          if m.castle != 32 then next := next+r.value 0 (rookTo m.dst)-r.value 0 (b.pos m.castle)
        if next < 0 then continue
        let child := b.make m pay
        if child.check r.g c then continue
        result := go opt more child (1-c) (w-(1-c)) (a-c) (depth+1)
          (pending && (c==1 || m.castle==32)) (doomed-pay) next result
        if result.status  !=  0 then return result
      return result
termination_by structural fuel => fuel

def root (opt : Run) (c w a prior : Nat) : Acc :=
  let r := opt.r
  let slack := (a:Int) + 2*(2*((a:Int)-pop r.missing)+r.extra) - r.base
  let cache : Cache := if opt.cache then Array.replicate 32768 none else #[]
  go opt (w+a) init c w a 0 (r.cm != 0) r.extra slack ⟨0,prior,cache⟩

def run (r : Config) (n : Nat) (memo : Bool) (prior : Nat := 0) : Nat × Nat :=
  let opt := Run.mk r memo (if n==18 && !memo then 1500000 else 0)
  let first := if n==18 then root opt 0 9 9 prior else root opt 1 (n/2) ((n+1)/2) prior
  let last := if n != 18 && first.status==0 then root opt 0 (n/2) (n/2) first.count else first
  (last.status,last.count-prior)
end BitSearch
