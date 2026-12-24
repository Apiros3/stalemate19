import Stalemate.Constructive.Range
import Stalemate.Bitboard.Geometry.GeoStep
namespace BitSearch.Fast.Site.Table
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
def xdist (a b : Nat) := ((file a:Int)-file b).natAbs
def ydist (a b : Nat) := ((rank a:Int)-rank b).natAbs
def aligned (a b : Nat) :=
  let x := xdist a b
  let y := ydist a b
  x*y==0 || x==y
def rays (a b : Nat) : MProd U U := Id.run do
  let d := max (xdist a b) (ydist a b)
  let dx := ((file b:Int)-file a) / d
  let dy := ((rank b:Int)-rank a) / d
  let mut pre : U := 0
  let mut post : U := 0
  for i in (List.range' 1 7) do
    let f := file a + dx*i
    let r := rank a + dy*i
    if f<0 || f≥8 || r<0 || r≥8 then break
    let bit := sq (r.toNat*8+f.toNat)
    if i < d then pre := pre ||| bit
    if i > d then post := post ||| bit
  return ⟨post,pre⟩

def officer (a b k : Nat) (go : A) : Id (ForInStep A) := do
  let x := xdist a b
  let y := ydist a b
  let ok := match k with
    | 0 => x*y==0
    | 1 => x*y==2
    | 2 => x==y
    | 3 => x*y==0 || x==y
    | _ => max x y==1
  if ok then
    let i := k*64+a
    return .yield (go.set! i (go[i]! ||| sq b))
  else return .yield go

def walk (a b c : Nat) := if c==0 then rank b == rank a + 1 else rank a == rank b + 1
def two (a b c : Nat) := if c==0 then rank a == 1 && rank b == 3 else rank a == 6 && rank b == 4
def hit (a b c : Nat) := xdist a b == 1 && walk a b c
def push (a b c : Nat) := xdist a b == 0 && (walk a b c || two a b c)
def soldier (a b c : Nat) (r : Pair) : Id (ForInStep Pair) := do
  let mut go := r.fst
  let mut take := r.snd
  if hit a b c then take := take.set! (64*c+a) (take[64*c+a]! ||| sq b)
  if push a b c then
    let i := (5+c)*64+a
    go := go.set! i (go[i]! ||| sq b)
  return .yield ⟨go,take⟩

def second (a b : Nat) (prev : Pair) : Pair :=
  Id.run ( forIn [:2] (MProd.mk (Id.run (forIn [:5] prev.fst (officer a b))) prev.snd) (soldier a b))

def finishCell (a b : Nat) (bet bey : A) (r : Pair) : Id (ForInStep Tables) := do
  let ⟨go,take⟩ := r
  if aligned a b then
    let ⟨post,pre⟩ := rays a b
    return .yield ⟨bet.set! (64*a+b) pre,bey.set! (64*a+b) post,go,take⟩
  else return .yield ⟨bet,bey,go,take⟩

def sep (a b : Nat) (z : Tables) : Id (ForInStep Tables) :=
  if a==b then .yield z
  else finishCell a b z.fst z.snd.fst (second a b z.snd.snd)

theorem apart (a b : Nat) (z : Tables) : job a b z=sep a b z := by
  simp only [job,sep,finishCell,rays,second,officer,soldier,walk,two,aligned,xdist,ydist,hit,push,
    Id.run,Id.bind_eq,Id.pure_eq,Std.Range.finite_forIn_eq_forIn_range']
  rfl
#print axioms apart
end BitSearch.Fast.Site.Table
