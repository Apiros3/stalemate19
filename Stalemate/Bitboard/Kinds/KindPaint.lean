import Stalemate.Bitboard.Kinds.KindViews
namespace BitSearch.Fast.Site.Layers
/-! The same `Board.make` stages as LinePaint, retaining an arbitrary
    piece-kind bitboard and allowing a promotion to change that board. -/
set_option maxHeartbeats 1000000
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

def press (v : Bool) (a k : Nat) (x : U) (s : Nat) :=
  if a=k then v ^^ bit x s else v

def fortInk (b : Board) (m : Move) (k s : Nat) (v : Bool) :=
  if m.castle<32 then press v 0 k (sq (b.pos m.castle) ||| sq (rookTo m.dst)) s else v
def moveInk (b : Board) (m : Move) (k s : Nat) (v : Bool) :=
  let u := if m.pr<6 then press (press v (b.kind m.id) k (sq (b.pos m.id)) s) m.pr k (sq m.dst) s
           else press v (b.kind m.id) k (sq (b.pos m.id) ||| sq m.dst) s
  fortInk b m k s u
def takeInk (b : Board) (m : Move) (k s : Nat) (v : Bool) :=
  if m.cap<32 then press v (b.kind m.cap) k (sq (b.pos m.cap)) s else v

variable {b : Board} {c k : Nat} {m : Move}
private theorem read_press (u : Board) {i : Nat} (t : U) (s : Nat) (hi : i<6) (hk : k<6) :
    bit (view (u.toggle i t) k) s=press (bit (view u k) s) i k t s := by
  rw [toggle_kind u i k t hi hk,press];split <;> simp [bit_xor]
private theorem fort_eq (b : Board) (m : Move) (hk : k<6) (s : Nat)
    (u : Board) (w bl : U) (x : ByteArray) :
    bit (view (last b m u w bl x) k) s=fortInk b m k s (bit (view u k) s) := by
  unfold last fortInk
  split
  · dsimp only
    split <;> rw [finish,view_base,read_press _ _ _ (by decide) hk]
  · rw [finish,view_base]
private theorem prom_eq (h : Safe b m c) (v : Rich b c) (hk : k<6) (s : Nat)
    (u : Board) (w bl : U) (x : ByteArray) :
    bit (view (promote b m u w bl x) k) s=moveInk b m k s (bit (view u k) s) := by
  unfold promote moveInk
  dsimp only
  split
  · next promoted =>
    rw [fort_eq _ _ hk,read_press _ _ _ promoted hk,read_press _ _ _ (v.smallKind _ h.mover) hk]
  · rw [fort_eq _ _ hk,read_press _ _ _ (v.smallKind _ h.mover) hk]

private theorem move_eq (h : Safe b m c) (v : Rich b c) (hk : k<6) (s pay : Nat)
    (u : Board) (w bl : U) (x : ByteArray) :
    bit (view (move b m pay u w bl x) k) s=moveInk b m k s (bit (view u k) s) := by
  unfold move paint
  dsimp only
  split <;> split <;> exact prom_eq h v hk _ _ _ _ _

theorem trace_layer (h : Safe b m c) (v : Rich b c) (hk : k<6) (s pay : Nat) :
    bit (view (b.make m pay) k) s=
      moveInk b m k s (takeInk b m k s (bit (view b k) s)) := by
  rw [all_eq,all,takeInk]
  split
  · next cap =>
    dsimp only
    split <;> rw [move_eq h v hk,read_press _ _ _ (v.smallKind _ cap) hk]
  · exact move_eq h v hk _ _ _ _ _ _

#print axioms trace_layer
end BitSearch.Fast.Site.Layers
