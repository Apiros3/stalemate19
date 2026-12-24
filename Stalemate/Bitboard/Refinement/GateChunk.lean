import Stalemate.Bitboard.Traversal.BitGate
import Stalemate.Bitboard.Cache.BitMemo
import Stalemate.Bitboard.Engine.Reach
import Stalemate.Bitboard.Cache.FastGroupProof
namespace BitSearch.Fast
open BitSearch.Correct
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

def oldMask (b : Board) (fn : U → Acc) (must victims : U) (free budget a : Nat)
    (groups : GroupInfo) : Acc := Id.run do
  let mut dst : U := ~~~0
  if free == pop must then dst := b.w ||| must ||| b.epBit
  if groups.count == a then dst := dst &&& groups.dests
  if groups.extra == budget then dst := dst &&& (groups.dests ||| victims)
  return fn dst

theorem oldMask_eq (b : Board) (fn : U → Acc) (must victims : U) (free budget a : Nat)
    (groups : GroupInfo) :
    oldMask b fn must victims free budget a groups =
    fn (blackMask b must victims free budget a groups) := by
  rw [blackMask_eq]
  simp only [oldMask,originalDest,Id.run,Id.bind_eq,Id.pure_eq,apply_ite fn]

def postMust (r : Config) (b : Board) (c a : Nat) (pending : Bool)
    (ex sp free : Nat) (victims : U) (groups : GroupInfo) (act : Continuation)
    (result : Acc) (must : U) : Acc :=
  if c==1 then oldMask b (fun dst => act ex sp (~~~0) dst result) must victims free (sp+free) a groups
  else if ex==0 && !pending then act ex sp (forcedAt r b) (~~~0) result
  else act ex sp (~~~0) (~~~0) result

def postCache (r : Config) (b : Board) (c a : Nat) (pending : Bool)
    (ex sp free : Nat) (req victims : U) (groups : GroupInfo) (act : Continuation)
    (result : Acc) : Acc :=
  let run := postMust r b c a pending ex sp free victims groups act result
  if free ≤ pop req then
    let m := masks r b sp pending req
    if pop m > free then result else run m
  else run 0

def postVictim (opt : Run) (b : Board) (c w a depth : Nat) (p : Bool) (dom slack : Int)
    (ex sp free : Nat) (req rights : U) (acc : Acc) (act : Continuation) (v : U) :=
  let r := opt.r
  let groups := originalGroups r.groups b rights v
  let finish := postCache r b c a p ex sp free req v groups act
  if groups.count>a || groups.extra>sp+free then acc else
  if opt.cache && depth≥4 && c==0 && slack≤255 && dom≤15 then
    let probed := BitSearch.visit r.g b w a p dom.toNat slack.toNat acc.count acc.tab
    if probed.status==3 then {probed with status:=0} else finish probed
  else finish acc

def normalHead (opt : Run) (b : Board) (c w a depth : Nat) (p : Bool) (dom slack : Int)
    (acc : Acc) (act : Continuation) :=
  if slack<0 then acc else
  if opt.cutoff != 0 && acc.count ≥ opt.cutoff then {acc with status:=2} else
  let r := opt.r
  let d := need r b p
  let z := {acc with count:=acc.count+1}
  if w < d || dom < 0 then z else
  let ex := w-d
  let sp := min ex dom.toNat
  let caps := pop b.w - pop r.home
  if caps > a then z else
  if c==0 && caps==0 && d==0 && !b.check r.g 0 && !b.canMove r.g 0 then {z with status:=1} else
  if (c==0 && w==0) || (c==1 && a==0) then z else
  let rights : U := if b.flags &&& 12 != 0 then 0x2800000000000000 else 0
  let req := r.block &&& (~~~(b.b ||| rights))
  if pop req>a then z else
  let f := postVictim opt b c w a depth p dom slack ex sp (a-caps) req rights z act
  let k := fun v => if c==1 then f (v ||| b.epBit) else f v
  let v := victimsAt r b
  if p then k (v ||| sq (if r.cm==1 then 5 else 3)) else k v

def rawV (opt : Run) (b : Board) (c w a depth : Nat) (pending : Bool) (doomed slack : Int)
    (ex sp free : Nat) (req rights : U) (acc : Acc) (act : Continuation) (victims : U) : Acc := Id.run do
    let r := opt.r
    let countReq := pop req
    let mut result := acc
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
    return act ex sp src dst result

def midHead (opt : Run) (b : Board) (c w a depth : Nat) (p : Bool) (dom slack : Int)
    (acc : Acc) (act : Continuation) :=
  if slack<0 then acc else
  if opt.cutoff != 0 && acc.count ≥ opt.cutoff then {acc with status:=2} else
  let r := opt.r
  let d := need r b p
  let z := {acc with count:=acc.count+1}
  if w < d || dom < 0 then z else
  let ex := w-d
  let sp := min ex dom.toNat
  let caps := pop b.w - pop r.home
  if caps > a then z else
  if c==0 && caps==0 && d==0 && !b.check r.g 0 && !b.canMove r.g 0 then {z with status:=1} else
  if (c==0 && w==0) || (c==1 && a==0) then z else
  let rights : U := if b.flags &&& 12 != 0 then 0x2800000000000000 else 0
  let req := r.block &&& (~~~(b.b ||| rights))
  if pop req>a then z else
  let f := rawV opt b c w a depth p dom slack ex sp (a-caps) req rights z act
  let k := fun v => if c==1 then f (v ||| b.epBit) else f v
  let v := victimsAt r b
  if p then k (v ||| sq (if r.cm==1 then 5 else 3)) else k v

theorem raw_victim_eq (opt : Run) (b : Board) (c w a depth : Nat) (p : Bool) (dom slack : Int)
    (ex sp free : Nat) (req rights : U) (acc : Acc) (act : Continuation) (v : U) :
    rawV opt b c w a depth p dom slack ex sp free req rights acc act v =
    postVictim opt b c w a depth p dom slack ex sp free req rights acc act v := by
  simp only [rawV,postVictim,postCache,postMust,oldMask,forcedAt,originalGroups,masks,Id.run,Id.bind_eq,Id.pure_eq]
  <;> rfl
#print axioms raw_victim_eq

theorem mid_eq (opt : Run) (b : Board) (c w a depth : Nat) (p : Bool) (dom slack : Int)
    (acc : Acc) (act : Continuation) :
    headCheck opt b c w a depth p dom slack acc act =
    midHead opt b c w a depth p dom slack acc act := by
  rfl
#print axioms mid_eq

theorem head_normal (opt : Run) (b : Board) (c w a depth : Nat) (p : Bool) (dom slack : Int)
    (acc : Acc) (act : Continuation) :
    headCheck opt b c w a depth p dom slack acc act =
    normalHead opt b c w a depth p dom slack acc act := by
  rw [mid_eq]
  simp only [midHead,raw_victim_eq,normalHead]
#print axioms head_normal
end BitSearch.Fast
