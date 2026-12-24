import Stalemate.Bitboard.Board.LineInvariant
namespace BitSearch.Fast.Site.Table
set_option maxHeartbeats 900000
set_option maxRecDepth 30000
abbrev Pair := MProd A A
abbrev Tables := MProd A (MProd A Pair)
def seed : Tables := ⟨Array.replicate 4096 0,Array.replicate 4096 0,Array.replicate 448 0,Array.replicate 128 0⟩
def job (a b : Nat) (z : Tables) : Id (ForInStep Tables) := do
  let mut bet := z.fst
  let mut bey := z.snd.fst
  let mut go := z.snd.snd.fst
  let mut take := z.snd.snd.snd
  if a == b then return .yield ⟨bet,bey,go,take⟩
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
  return .yield ⟨bet,bey,go,take⟩

def strip (a : Nat) (z : Tables) : Id (ForInStep Tables) := do
  let y ← forIn [:64] z (job a)
  let ⟨bet,bey,go,take⟩ := y
  return .yield ⟨bet,bey,go,take⟩

def finish (z : Tables) : Id Geo := do
  let ⟨bet,bey,go,take⟩ := z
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


def built : Tables := Id.run (forIn [:64] seed strip)
theorem link : geometry = finish built := by rfl
#print axioms link
end BitSearch.Fast.Site.Table
