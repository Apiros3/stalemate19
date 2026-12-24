import Stalemate.Bitboard.Model.BitSearch

/-! A streaming implementation of the same search. We use the existing
    board, geometry, costs, cache and configuration. Uses only safe Lean definitions. -/
namespace BitSearch.Fast
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

/-- A product by a constant power of two avoids allocating arbitrary precision
    shift temporaries in the key calculation. -/
def mark (g : Geo) (b : Board) (w a : Nat) (pending : Bool) (dom slack : Nat)
    (count : Nat) (tab : Cache) : Acc := Id.run do
  let mut hash : UInt32 := 0
  for i in [:32] do hash := hash ^^^ g.crc[65*i+b.pos i]!
  let x := (hash &&& 32767).toNat
  let flags := (slack * 16777216) ||| (dom * 1048576) ||| (w * 65536) ||| (a * 4096) |||
    (pending.toNat * 1024) ||| (b.flags * 64) ||| (if b.ep==64 then 0 else b.ep)
  if let some old := tab[x]! then
    if old.flags == flags && samePosition old.bytes b.idx then return ⟨3,count,tab⟩
  return ⟨0,count,tab.set! x (some ⟨b.idx,flags⟩)⟩

theorem mark_eq (g : Geo) (b : Board) (w a : Nat) (pending : Bool) (dom slack count : Nat)
    (tab : Cache) : mark g b w a pending dom slack count tab =
      visit g b w a pending dom slack count tab := by
  simp only [mark,visit,Nat.shiftLeft_eq]
  <;> rfl

/-- Single board record for an ordinary quiet move. -/
def quiet (b : Board) (i k a t pay : Nat) : Board :=
  let mask := sq a ||| sq t
  let xs := ((b.idx.set! a 32).set! t i.toUInt8).set! (64+i) t.toUInt8
  let xs := if pay == 1 then xs.set! (128+i) (xs[128+i]! + 1) else xs
  let ep := if k==5 && (a+16==t || t+16==a) then (a+t)/2 else 64
  ⟨xs, if i<16 then b.w ^^^ mask else b.w, if i<16 then b.b else b.b ^^^ mask,
    if k==0 then b.ro ^^^ mask else b.ro, if k==1 then b.kn ^^^ mask else b.kn,
    if k==2 then b.bi ^^^ mask else b.bi, if k==3 then b.qu ^^^ mask else b.qu,
    if k==4 then b.ki ^^^ mask else b.ki, if k≥5 then b.pa ^^^ mask else b.pa,
    remRights b.flags i, ep⟩

@[inline] def make (b : Board) (i k a t cap pr rook pay : Nat) :=
  if cap==32 && pr==6 && rook==32 then quiet b i k a t pay
  else b.make ⟨i,t,cap,pr,rook⟩ pay

def ray (g : Geo) (s : Nat) (occ : U) : Nat → U → Bool
  | 0,_ => false
  | n+1,x => if x==0 then false else
    if g.between[lsb x*64+s]! &&& occ == 0 then true
    else ray g s occ n (eraseLow x)

def inCheck (b : Board) (g : Geo) (c : Nat) : Bool :=
  let s := b.pos (c*16+4)
  let enemies := b.ours (1-c)
  let pawns := g.take[c*64+s]! &&& b.pa
  let close := pawns ||| (g.go[64+s]! &&& b.kn) ||| (g.go[256+s]! &&& b.ki)
  if close &&& enemies != 0 then true else
  let rays := (g.go[s]! &&& (b.ro ||| b.qu)) ||| (g.go[128+s]! &&& (b.bi ||| b.qu))
  let hits := rays &&& enemies
  hits != 0 && ray g s (b.w ||| b.b) 64 hits

abbrev VisitMove := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Acc → Acc

@[specialize] def promotions (fn : VisitMove) (i k a t cap : Nat) (s : Acc) : Acc :=
  let x := fn i k a t cap 3 32 s
  if x.status != 0 then x else
  let y := fn i k a t cap 0 32 x
  if y.status != 0 then y else
  let z := fn i k a t cap 2 32 y
  if z.status != 0 then z else fn i k a t cap 1 32 z

@[specialize] def targets (fn : VisitMove) (b : Board) (g : Geo)
    (occ : U) (i k a : Nat) : Nat → U → Acc → Acc
  | 0,_,s => s
  | fuel+1,x,s =>
    if x == 0 then s else
    let t := lsb x
    let rest := eraseLow x
    if g.between[a*64+t]! &&& occ != 0 then targets fn b g occ i k a fuel rest s else
    let cap := (b.idx.get! (if k == 5 && t == b.ep then t ^^^ 8 else t)).toNat
    let next := if k==5 && (t<8 || t≥56) then promotions fn i k a t cap s
                else fn i k a t cap 6 32 s
    if next.status != 0 then next else targets fn b g occ i k a fuel rest next

@[specialize] def sources (fn : VisitMove) (b : Board) (g : Geo) (c : Nat)
    (occ take allowed : U) : Nat → U → Acc → Acc
  | 0,_,s => s
  | fuel+1,x,s =>
    if x == 0 then s else
    let a := lsb x
    let i := (b.idx.get! a).toNat
    let k := (b.idx.get! (96+i)).toNat
    let cand := if k==5 then
        (g.go[(5+c)*64+a]! &&& (~~~occ)) ||| (g.take[c*64+a]! &&& take)
      else g.go[k*64+a]!
    let next := targets fn b g occ i k a 64 (cand &&& allowed) s
    if next.status != 0 then next else
      sources fn b g c occ take allowed fuel (eraseLow x) next

@[specialize] def castle (fn : VisitMove) (b : Board) (g : Geo) (c : Nat)
    (occ dst : U) (j : Nat) (s : Acc) : Acc :=
  if b.flags &&& (if c==0 then (if j==0 then 1 else 2) else (if j==0 then 4 else 8)) == 0 then s else
  let rook := 7*j+16*c
  let king := 4+16*c
  let a := b.pos king
  let t := if j==0 then a-2 else a+2
  if dst &&& sq t != 0 && g.between[a*64+b.pos rook]! &&& occ == 0 &&
      !b.check g c && !b.attacked g ((a+t)/2) c then
    fn king 4 a t 32 6 rook s
  else s

@[inline] def stream (fn : VisitMove) (b : Board) (g : Geo) (c : Nat)
    (src dst : U) (s : Acc) : Acc :=
  let own := b.ours c
  let opp := b.ours (1-c)
  let occ := own ||| opp
  let mask := own &&& src
  let next := sources fn b g c occ (opp ||| b.epBit) (dst &&& (~~~(own ||| b.ki))) 64 mask s
  if next.status != 0 || b.flags &&& (if c==0 then 3 else 12) == 0 || mask &&& b.ki == 0 then next else
  let long := castle fn b g c occ dst 0 next
  if long.status != 0 then long else castle fn b g c occ dst 1 long

def victimsAt (r : Config) (b : Board) : U := Id.run do
  let mut mask : U := 0
  for i in Mask.mk r.missing do
    let s := b.pos i
    if s != 64 then mask := mask ||| sq s
  return mask

def forcedAt (r : Config) (b : Board) : U := Id.run do
  let mut mask : U := 0
  for i in [:16] do
    if r.tar[i]! != 64 && r.cost b i (b.pos i) > 0 then mask := mask ||| sq (b.pos i)
  return mask

/-- The current victim squares and nonzero distance squares depend only on
    White pieces. Black may capture only an identity without a target. -/
abbrev Recurse := Board → Bool → Int → Int → Nat → U → U → Acc → Acc

@[specialize] def step (fn : Recurse) (r : Config) (b : Board) (c : Nat) (pending : Bool)
    (dom slack : Int) (ex sp d : Nat) (vic forced : U)
    (i k a t cap pr rook : Nat) (s : Acc) : Acc :=
  if c==0 then
    let tag := r.tar[i]!
    let missing := tag == 64
    let old := r.cost b i a
    let new := r.cost b i t
    let allowed := if rook != 32 then pending && rook == (if r.cm==1 then 7 else 0)
      else !(pending && (i==4 || i==(if r.cm==1 then 7 else 0))) &&
        (pr==6 || missing || pr==r.kind[i]!) &&
        (if missing then sp != 0 else (pending && a==tag) || new+1 ≤ old+ex)
    if !allowed then s else
    let pay := (missing && rook==32).toNat
    let next := if cap<32 && (i<8 || r.kind[i]! != 5 || missing)
                then slack-r.value (b.kind cap) (b.pos cap) else slack
    if next<0 then s else
    let child := make b i k a t cap pr rook pay
    if inCheck child r.g 0 then s else
    if pending then
      let p := rook==32
      fn child p (dom-pay) next (need r child p) (victimsAt r child) (forcedAt r child) s
    else if missing then
      fn child false (dom-pay) next d (vic ^^^ (sq a ||| sq t)) forced s
    else
      let finish := if pr==6 then new else r.cost child i t
      let src := (forced &&& (~~~sq a)) ||| (if finish==0 then 0 else sq t)
      fn child false dom next (d-old+finish) vic src s
  else
    if cap<32 && r.tar[cap]! != 64 then s else
    let charge := if cap==32 then 2 else b.paid cap
    let next := slack+r.value (if pr==6 then k else pr) t - r.value k a - 1 - 2*(charge:Int)
    let next := if rook==32 then next else next+r.value 0 (rookTo t)-r.value 0 (b.pos rook)
    if next<0 then s else
    let child := make b i k a t cap pr rook 0
    if inCheck child r.g 1 then s else
    let victims := if cap<32 then vic &&& (~~~sq (b.pos cap)) else vic
    let d := if pending && child.flags &&& (if r.cm==1 then 2 else 1) == 0 then 99 else d
    fn child pending dom next d victims forced s

structure GroupInfo where
  count : Nat
  extra : Nat
  dests : U

def inspect (groups : Array Group) (diag axes any victims : U) :
    Nat → Nat → Nat → U → GroupInfo
  | 0, n, e, ds => ⟨n,e,ds⟩
  | j+1,n,e,ds =>
    let g := groups[j]!
    let occupied := if g.kind==2 then diag else if g.kind==0 then axes else any
    if g.opts &&& occupied != 0 then inspect groups diag axes any victims j n e ds
    else inspect groups diag axes any victims j (n+1) (e+(g.opts &&& victims == 0).toNat) (ds ||| g.opts)

def reachSome (r : Config) (b : Board) (q sp : Nat) (pending : Bool) : Nat → U → Bool
  | 0, _ => false
  | n+1, x =>
    if x==0 then false else
    let i := lsb x
    let s := b.pos i
    let k := (b.idx.get! (96+i)).toNat
    if s != 64 && (distance r.g k s q ≤ sp || (k == 5 && (sp ≥ 7-rank s ||
         (q+8==s && b.ep==q) || (sp != 0 && rank s==1 && q==s+8))) ||
         (pending && i==(if r.cm==1 then 7 else 0))) then true
    else reachSome r b q sp pending n (eraseLow x)

def mustMove (r : Config) (b : Board) (sp : Nat) (pending : Bool) : Nat → U → U → U
  | 0,_,ds => ds
  | n+1,x,ds =>
    if x==0 then ds else
    let q := lsb x
    let mask := if reachSome r b q sp pending 16 r.missing then ds else ds ||| sq q
    mustMove r b sp pending n (eraseLow x) mask

@[inline] def blackMask (b : Board) (must victims : U) (free budget a : Nat) (groups : GroupInfo) :=
  let take := if free == pop must then b.w ||| must ||| b.epBit else ~~~0
  let pin := if groups.count == a then groups.dests else ~~~0
  let points := if groups.extra == budget then groups.dests ||| victims else ~~~0
  take &&& pin &&& points

def go (opt : @& Run) : Nat → Board → Nat → Nat → Nat → Nat → Bool → Int → Int →
    Nat → U → U → Acc → Acc
  | fuel,b,c,w,a,depth,pending,doomed,slack,d,vic,forced,acc =>
    if slack < 0 then acc else
    if opt.cutoff != 0 && acc.count ≥ opt.cutoff then {acc with status:=2} else
    let r := opt.r
    let bumped := {acc with count:=acc.count+1}
    if w < d || doomed < 0 then bumped else
    let ex := w-d
    let sp := min ex doomed.toNat
    let caps := pop b.w - pop r.home
    if caps > a then bumped else
    if c==0 && caps==0 && d==0 && !b.check r.g 0 && !b.canMove r.g 0 then
      {bumped with status:=1}
    else if (c==0 && w==0) || (c==1 && a==0) then bumped else
    let rights : U := if b.flags &&& 12 != 0 then 0x2800000000000000 else 0
    let req := r.block &&& (~~~(b.b ||| rights))
    let countReq := pop req
    if countReq > a then bumped else
    let free := a-caps
    let victims := vic ||| (if pending then sq (if r.cm==1 then 5 else 3) else 0)
                       ||| (if c==1 then b.epBit else 0)
    let diag := (b.bi ||| b.qu) &&& b.b
    let axes := ((b.ro ||| b.qu) &&& b.b) ||| rights
    let groups := inspect r.groups diag axes (b.b ||| rights) victims r.groups.size 0 0 0
    if groups.count>a || groups.extra>sp+free then bumped else
    let result := if opt.cache && depth≥4 && c==0 && slack≤255 && doomed≤15 then
        mark r.g b w a pending doomed.toNat slack.toNat bumped.count bumped.tab
      else bumped
    if result.status==3 then {result with status:=0} else
    let must := if free ≤ countReq then mustMove r b sp pending 64 req 0 else 0
    if pop must > free then result else
    let src := if c==0 && ex==0 && !pending then forced else if c==0 && sp==0 && !pending then ~~~vic else ~~~0
    let dst := if c==1 then blackMask b must victims free (sp+free) a groups &&& (~~~b.w ||| vic) else ~~~0
    match fuel with
    | 0 => result
    | more+1 =>
      let descend := fun child p dom budget demand alive mask acc' =>
        go opt more child (1-c) (w-(1-c)) (a-c) (depth+1) p dom budget demand alive mask acc'
      stream (step descend r b c pending doomed slack ex sp d vic forced) b r.g c src dst result
termination_by structural fuel => fuel

def root (opt : Run) (c w a prior : Nat) : Acc :=
  let r := opt.r
  let slack := (a:Int) + 2*(2*((a:Int)-pop r.missing)+r.extra) - r.base
  let cache : Cache := if opt.cache then Array.replicate 32768 none else #[]
  go opt (w+a) init c w a 0 (r.cm != 0) r.extra slack (need r init (r.cm != 0)) (victimsAt r init) (forcedAt r init) ⟨0,prior,cache⟩

def run (r : Config) (n : Nat) (memo : Bool) (prior : Nat := 0) : Nat × Nat :=
  let opt := Run.mk r memo (if n==18 && !memo then 1500000 else 0)
  let first := if n==18 then root opt 0 9 9 prior else root opt 1 (n/2) ((n+1)/2) prior
  let last := if n != 18 && first.status==0 then root opt 0 (n/2) (n/2) first.count else first
  (last.status,last.count-prior)
end BitSearch.Fast
