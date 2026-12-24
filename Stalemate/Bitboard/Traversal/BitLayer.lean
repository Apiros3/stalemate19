import Stalemate.Bitboard.Traversal.BitCut

/-! Exact decomposition of BitSearch.go at the call site. -/
namespace BitSearch.Correct
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

abbrev Worker := Board → Nat → Nat → Nat → Nat → Bool → Int → Int → Acc → Acc
abbrev Continuation := Nat → Nat → U → U → Acc → Acc

def headCheck (opt : Run) (b : Board) (c w a depth : Nat) (pending : Bool)
    (doomed slack : Int) (acc : Acc) (act : Continuation) : Acc := Id.run do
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
    return act ex sp src dst result

def expand (opt : Run) (b : Board) (c w a depth : Nat) (pending : Bool)
    (doomed slack : Int) (lower : Worker) (ex sp : Nat) (src dst : U) (acc : Acc) : Acc := Id.run do
      let r := opt.r
      let mut result := acc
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
        result := lower child (1-c) (w-(1-c)) (a-c) (depth+1)
          (pending && (c==1 || m.castle==32)) (doomed-pay) next result
        if result.status  !=  0 then return result
      return result

theorem go_zero (opt : Run) (b : Board) (c w a depth : Nat) (pending : Bool)
    (doomed slack : Int) (acc : Acc) :
    go opt 0 b c w a depth pending doomed slack acc =
    headCheck opt b c w a depth pending doomed slack acc (fun _ _ _ _ x => x) := by
  rfl

theorem go_succ (opt : Run) (f : Nat) (b : Board) (c w a depth : Nat) (pending : Bool)
    (doomed slack : Int) (acc : Acc) :
    go opt (f+1) b c w a depth pending doomed slack acc =
    headCheck opt b c w a depth pending doomed slack acc
      (expand opt b c w a depth pending doomed slack (go opt f)) := by
  rfl
#print axioms go_succ
end BitSearch.Correct
