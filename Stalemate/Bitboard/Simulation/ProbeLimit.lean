import Stalemate.Bitboard.Simulation.ProbeFold
namespace BitSearch.Correct.Physical
open Chess.Cpp
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
variable {cfg : Config} {r : Chess.Cpp.Config} {rel : Frame → Node → Prop}


def tailCheck (cfg : Config) (b : Board) (c w a depth : Nat) (pending : Bool)
    (doomed slack : Int) (acc : BitSearch.Acc) (leaf : BitSearch.Acc → Gate)
    (act : Nat → Nat → U → U → BitSearch.Acc → Gate) : Gate := Id.run do
    let r := cfg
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
    if false && depth≥4 && c==0 && slack≤255 && doomed≤15 then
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


theorem gate_intro (l : Nat) (x : Frame) (a : BitSearch.Acc) :
    gate ⟨cfg,false,l⟩ x a =
    if x.slack<0 then Gate.stop a else
    if l != 0 && a.count ≥ l then Gate.stop {a with status:=2} else
    tailCheck cfg x.b x.c x.w x.a x.depth x.pending x.dom x.slack a Gate.stop Gate.branch := rfl

theorem gate_limit {l : Nat} (x : Frame) (a : BitSearch.Acc)
    (lim : l=0 ∨ a.count<l) :
    gate ⟨cfg,false,l⟩ x a = gate ⟨cfg,false,0⟩ x a := by
  have e : (l != 0 && a.count ≥ l) = false := by
    rcases lim with rfl|small
    · simp
    · simp [Nat.not_le.mpr small]
  rw [gate_intro,gate_intro,e]
  rfl
theorem restrict (data : Direct ⟨cfg,false,0⟩ r rel) (l : Nat) :
    Direct ⟨cfg,false,l⟩ r rel := by
  refine ⟨data.state,?_⟩
  · intro x n h hs hw hd a z lim
    have fit := data.later _ _ h hs hw hd a z (.inl rfl)
    unfold Fits
    rw [gate_limit _ _ lim]
    exact fit

#print axioms restrict
end BitSearch.Correct.Physical
