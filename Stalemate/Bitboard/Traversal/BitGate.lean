import Stalemate.Bitboard.Traversal.BitVisit
namespace BitSearch.Correct
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

inductive Gate
  | stop (a : Acc)
  | branch (ex sp : Nat) (src dst : U) (a : Acc)

def Gate.follow (k : Continuation) : Gate → Acc
  | .stop a => a
  | .branch e s src dst a => k e s src dst a

def prepare {α : Type} (opt : Run) (b : Board) (c w a depth : Nat) (pending : Bool)
    (doomed slack : Int) (acc : Acc) (leaf : Acc → α) (act : Nat → Nat → U → U → Acc → α) : α := Id.run do
    if slack < 0 then return leaf acc
    if opt.cutoff  !=  0 && acc.count ≥ opt.cutoff then return leaf {acc with status:=2}
    let r := opt.r
    let mut result := {acc with count:=acc.count+1}
    let d := need r b pending
    if w < d || doomed < 0 then return leaf result
    let ex := w-d
    let sp := min ex doomed.toNat
    let caps := pop b.w - pop r.home
    if caps > a then return leaf result
    if c==0 && caps==0 && d==0 && !b.check r.g 0 && !b.canMove r.g 0 then
      return leaf {result with status:=1}
    if (c==0 && w==0) || (c==1 && a==0) then return leaf result
    let rights : U := if b.flags &&& 12  !=  0 then 0x2800000000000000 else 0
    let req := r.block &&& (~~~(b.b ||| rights))
    let countReq := pop req
    if countReq > a then return leaf result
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
    if ngr>a || extra>sp+free then return leaf result
    if opt.cache && depth≥4 && c==0 && slack≤255 && doomed≤15 then
      result := BitSearch.visit r.g b w a pending doomed.toNat slack.toNat result.count result.tab
      if result.status==3 then return leaf {result with status:=0}
    let mut must : U := 0
    if free ≤ countReq then
      for q in Mask.mk req do
        if !reachable r b q sp pending then must := must ||| sq q
      if pop must > free then return leaf result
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

def gate (opt : Run) (x : Frame) (a : Acc) :=
  prepare opt x.b x.c x.w x.a x.depth x.pending x.dom x.slack a Gate.stop Gate.branch

theorem gate_eq (opt : Run) (x : Frame) (a : Acc) (k : Continuation) :
    check opt x a k = (gate opt x a).follow k := by
  have distribute (p : Prop) [Decidable p] (a b : Gate) :
      Gate.follow k (if p then a else b) = (if p then Gate.follow k a else Gate.follow k b) := by
    split <;> rfl
  have stop (a : Acc) : Gate.follow k (.stop a) = a := rfl
  have step (e s : Nat) (src dst : U) (a : Acc) : Gate.follow k (.branch e s src dst a) = k e s src dst a := rfl
  simp only [check,headCheck,gate,prepare,Id.run,Id.bind_eq, Id.pure_eq,distribute,stop,step]
  rfl
#print axioms gate_eq
end BitSearch.Correct
