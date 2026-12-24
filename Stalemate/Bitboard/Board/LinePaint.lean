import Stalemate.Bitboard.Board.LineStage
namespace BitSearch.Fast.Site.Paint
/-! A projection of the concrete move retaining just three word fields.
    The stages below unfold to Board.make by reflexivity. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
private def finish (b : Board) (m : Move) (u : Board) (w bl : U) (xs : ByteArray) :=
  let src := b.pos m.id
  let k := b.kind m.id
  let ep := if k==5 && (src+16==m.dst || m.dst+16==src) then (src+m.dst)/2 else 64
  {u with idx:=xs,w:=w,b:=bl,flags:=remRights (remRights b.flags m.id) m.cap,ep:=ep}

private def last (b : Board) (m : Move) (u : Board) (w bl : U) (xs : ByteArray) :=
  if m.castle < 32 then
    let p := b.pos m.castle
    let q := rookTo m.dst
    let t := sq p ||| sq q
    let u := u.toggle 0 t
    let xs := ((xs.set! p 32).set! q m.castle.toUInt8).set! (64+m.castle) q.toUInt8
    if m.id < 16 then finish b m u (w ^^^ t) bl xs
    else finish b m u w (bl ^^^ t) xs
  else finish b m u w bl xs

private def promote (b : Board) (m : Move) (u : Board) (w bl : U) (xs : ByteArray) :=
  let src := b.pos m.id
  let k := b.kind m.id
  if m.pr < 6 then
    last b m ((u.toggle k (sq src)).toggle m.pr (sq m.dst)) w bl (xs.set! (96+m.id) m.pr.toUInt8)
  else last b m (u.toggle k (sq src ||| sq m.dst)) w bl xs

private def paint (b : Board) (m : Move) (u : Board) (w bl : U) (xs : ByteArray) :=
  let mask := sq (b.pos m.id) ||| sq m.dst
  if m.id < 16 then promote b m u (w ^^^ mask) bl xs
  else promote b m u w (bl ^^^ mask) xs

private def move (b : Board) (m : Move) (pay : Nat) (u : Board) (w bl : U) (xs : ByteArray) :=
  let ys := ((xs.set! (b.pos m.id) 32).set! m.dst m.id.toUInt8).set! (64+m.id) m.dst.toUInt8
  if pay==1 then paint b m u w bl (ys.set! (128+m.id) (ys[128+m.id]! + 1))
  else paint b m u w bl ys

private def all (b : Board) (m : Move) (pay : Nat) :=
  if m.cap < 32 then
    let s := b.pos m.cap
    let xs := (b.idx.set! (64+m.cap) 64).set! s 32
    let u := b.toggle (b.kind m.cap) (sq s)
    if m.cap < 16 then move b m pay u (b.w ^^^ sq s) b.b (xs.set! (128+m.cap) 0)
    else move b m pay u b.w (b.b ^^^ sq s) xs
  else move b m pay b b.w b.b b.idx

private theorem all_eq (b : Board) (m : Move) (pay : Nat) : b.make m pay=all b m pay := by
  rfl

def afterEP (b : Board) (m : Move) :=
  let src := b.pos m.id
  if b.kind m.id==5 && (src+16==m.dst || m.dst+16==src) then (src+m.dst)/2 else 64

def ink (u : Board) := (u.ep,u.w,u.b,u.ki)

theorem toggle (u : Board) (k : Nat) (mask : U) :
    (u.toggle k mask).ki=if k=4 then u.ki ^^^ mask else u.ki := by
  unfold Board.toggle
  split <;> simp_all

def finishInk (b : Board) (m : Move) (w bl k : U) :=
  (afterEP b m,w,bl,k)
def castleInk (b : Board) (m : Move) (w bl k : U) :=
  if m.castle<32 then
    let t := sq (b.pos m.castle) ||| sq (rookTo m.dst)
    if m.id<16 then finishInk b m (w ^^^ t) bl k else finishInk b m w (bl ^^^ t) k
  else finishInk b m w bl k
def mask (b : Board) (m : Move) := sq (b.pos m.id) ||| sq m.dst
def motionInk (b : Board) (m : Move) (w bl k : U) :=
  let a := if b.kind m.id=4 then k ^^^ mask b m else k
  if m.id<16 then castleInk b m (w ^^^ mask b m) bl a
  else castleInk b m w (bl ^^^ mask b m) a
def allInk (b : Board) (m : Move) :=
  if m.cap<32 then
    let z := sq (b.pos m.cap)
    if m.cap<16 then motionInk b m (b.w ^^^ z) b.b b.ki else motionInk b m b.w (b.b ^^^ z) b.ki
  else motionInk b m b.w b.b b.ki

private theorem castle_eq (b : Board) (m : Move) (u : Board) (w bl : U) (x : ByteArray) :
    ink (last b m u w bl x) = castleInk b m w bl u.ki := by
  unfold last castleInk
  split
  · dsimp only
    split <;> simp only [finish,ink,finishInk,afterEP,toggle,show (0:Nat)≠4 by decide,if_false]
  · rfl

variable {b : Board} {c : Nat} {m : Move}
private theorem promotion_eq (h : Safe b m c) (u : Board) (w bl : U) (x : ByteArray) :
    ink (promote b m u w bl x) =
    castleInk b m w bl (if b.kind m.id=4 then u.ki ^^^ mask b m else u.ki) := by
  unfold promote
  dsimp only
  split
  · next p =>
    obtain ⟨k,d⟩ := h.promo p
    rw [castle_eq,toggle,toggle,if_neg d,k,if_neg (by decide : (5:Nat)≠4),if_neg (by decide : (5:Nat)≠4)]
  · rw [castle_eq,toggle];rfl

private theorem step_eq (h : Safe b m c) (u : Board) (w bl : U) (x : ByteArray) :
    ink (paint b m u w bl x) = motionInk b m w bl u.ki := by
  unfold paint motionInk
  dsimp only
  split <;> exact promotion_eq h _ _ _ _

private theorem move_eq (h : Safe b m c) (pay : Nat) (u : Board) (w bl : U) (x : ByteArray) :
    ink (move b m pay u w bl x) = motionInk b m w bl u.ki := by
  unfold move
  dsimp only
  split <;> exact step_eq h _ _ _ _

theorem all_ink (h : Safe b m c) (pay : Nat)
    (k : ∀ i, i<32 → (b.kind i=4 ↔ roy i=true)) :
    ink (b.make m pay)=allInk b m := by
  rw [all_eq,all,allInk]
  split
  · next cap =>
    have no : b.kind m.cap≠4 := fun e => Bool.noConfusion (((k _ cap).mp e).symm.trans (h.taken cap).2.2.1)
    dsimp only
    split <;> rw [move_eq h,toggle,if_neg no]
  · exact move_eq h _ _ _ _ _

#print axioms all_ink
end BitSearch.Fast.Site.Paint
