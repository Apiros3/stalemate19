import Stalemate.Generation.Setup.MakeShape
namespace BitSearch.Fast
open BitSearch.Correct
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Edit
variable {b : Board} {m : Move} {pay i j : Nat} {v : UInt8} {xs : ByteArray}

theorem write_size (xs : ByteArray) (i : Nat) (v : UInt8) :
    (xs.set! i v).size=xs.size := by
  cases xs
  simp [ByteArray.set!,ByteArray.size,Array.set!]

theorem write_read (h : j<xs.size) (i : Nat) (v : UInt8) :
    (xs.set! i v)[j]! = if i=j then v else xs[j]! := by
  have bound : j < (xs.set! i v).size := by rw [write_size]; assumption
  rw [getElem!_pos (xs.set! i v) j bound,getElem!_pos xs j h]
  cases xs
  rename_i xs
  exact Array.getElem_setIfInBounds (xs:=xs) (i:=i) (a:=v) h

def taken (b : Board) (m : Move) :=
  if m.cap < 32 then
    let x := (b.idx.set! (64+m.cap) 64).set! (b.pos m.cap) 32
    if m.cap<16 then x.set! (128+m.cap) 0 else x
  else b.idx

def moved (b : Board) (m : Move) :=
  (((taken b m).set! (b.pos m.id) 32).set! m.dst m.id.toUInt8).set! (64+m.id) m.dst.toUInt8

def charged (b : Board) (m : Move) (pay : Nat) :=
  let x := moved b m
  if pay==1 then x.set! (128+m.id) (x[128+m.id]! + 1) else x

def promoted (b : Board) (m : Move) (pay : Nat) :=
  let x := charged b m pay
  if m.pr<6 then x.set! (96+m.id) m.pr.toUInt8 else x

def done (b : Board) (m : Move) (pay : Nat) :=
  let x := promoted b m pay
  if m.castle<32 then
    let q := rookTo m.dst
    ((x.set! (b.pos m.castle) 32).set! q m.castle.toUInt8).set! (64+m.castle) q.toUInt8
  else x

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

private def doneEq (b : Board) (m : Move) (pay : Nat) (u : Board) :=
  u.idx=done b m pay ∧ u.flags=remRights (remRights b.flags m.id) m.cap

private theorem last_ok (b : Board) (m : Move) (pay : Nat) (u : Board) (w bl : U) :
    doneEq b m pay (last b m u w bl (promoted b m pay)) := by
  unfold last
  split
  · next castle =>
    dsimp only
    split <;> simp only [doneEq,finish,done,castle,if_true,and_self]
  · next no => simp only [doneEq,finish,done,no,if_false,and_self]

private theorem promote_ok (b : Board) (m : Move) (pay : Nat) (u : Board) (w bl : U) :
    doneEq b m pay (promote b m u w bl (charged b m pay)) := by
  by_cases yes : m.pr<6
  · simpa only [promote,promoted,yes,if_true] using
      last_ok b m pay ((u.toggle (b.kind m.id) (sq (b.pos m.id))).toggle m.pr (sq m.dst)) w bl
  · simpa only [promote,promoted,yes,if_false] using
      last_ok b m pay (u.toggle (b.kind m.id) (sq (b.pos m.id) ||| sq m.dst)) w bl

private theorem paint_ok (b : Board) (m : Move) (pay : Nat) (u : Board) (w bl : U) :
    doneEq b m pay (paint b m u w bl (charged b m pay)) := by
  unfold paint
  dsimp only
  split <;> exact promote_ok b m pay _ _ _

private theorem move_ok (b : Board) (m : Move) (pay : Nat) (u : Board) (w bl : U) :
    doneEq b m pay (move b m pay u w bl (taken b m)) := by
  by_cases yes : (pay==1)=true <;>
    simpa only [move,charged,moved,yes,if_true,if_false] using paint_ok b m pay u w bl

theorem make_bytes (b : Board) (m : Move) (pay : Nat) :
    (b.make m pay).idx=done b m pay ∧
    (b.make m pay).flags=remRights (remRights b.flags m.id) m.cap := by
  rw [all_eq]
  change doneEq _ _ _ _
  by_cases cap : m.cap<32
  · let u := b.toggle (b.kind m.cap) (sq (b.pos m.cap))
    by_cases side : m.cap<16
    · simpa only [all,taken,cap,side,if_true] using
        move_ok b m pay u (b.w ^^^ sq (b.pos m.cap)) b.b
    · simpa only [all,taken,cap,side,if_true,if_false] using
        move_ok b m pay u b.w (b.b ^^^ sq (b.pos m.cap))
  · simpa only [all,taken,cap,if_false] using move_ok b m pay b b.w b.b

#print axioms make_bytes
end Edit
end BitSearch.Fast
