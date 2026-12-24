import Stalemate.Bitboard.Refinement.MaskDeltas
namespace BitSearch.Fast
open BitSearch.Correct
set_option maxHeartbeats 900000
set_option maxRecDepth 9000

def permit (r : Config) (b : Board) (p : Bool) (m : Move) (ex sp : Nat) :=
  let i := m.id
  let tag := r.tar[i]!
  let missing := tag == 64
  let a := b.pos i
  if m.castle != 32 then p && m.castle == (if r.cm==1 then 7 else 0)
  else !(p && (i==4 || i==(if r.cm==1 then 7 else 0))) &&
    (m.pr==6 || missing || m.pr==r.kind[i]!) &&
    (if missing then sp != 0 else (p && a==tag) || r.cost b i m.dst+1 ≤ r.cost b i a+ex)

def payment (r : Config) (m : Move) := (r.tar[m.id]! == 64 && m.castle==32).toNat
def nextW (r : Config) (b : Board) (m : Move) (sl : Int) :=
  if m.cap<32 && (m.id<8 || r.kind[m.id]! != 5 || r.tar[m.id]! == 64)
  then sl - r.value (b.kind m.cap) (b.pos m.cap) else sl

def nextB (r : Config) (b : Board) (m : Move) (sl : Int) :=
  let charge := if m.cap==32 then 2 else b.paid m.cap
  let k := b.kind m.id
  let next := sl+r.value (if m.pr==6 then k else m.pr) m.dst -
            r.value k (b.pos m.id) - 1 - 2*(charge:Int)
  if m.castle==32 then next else next+r.value 0 (rookTo m.dst)-r.value 0 (b.pos m.castle)

private def oldW (r : Config) (b : Board) (p : Bool) (m : Move) (ex sp : Nat)
    (skip : Acc) (f : Nat → Acc) :=
  let i := m.id
  if m.castle != 32 then
    if !p || m.castle != (if r.cm==1 then 7 else 0) then skip else f 0
  else
    if p && (i==4 || i==(if r.cm==1 then 7 else 0)) then skip else
    if m.pr != 6 && r.tar[i]! != 64 && m.pr != r.kind[i]! then skip else
    if r.tar[i]! == 64 then
      if sp==0 then skip else f 1
    else if (!p || b.pos i != r.tar[i]!) &&
        r.cost b i m.dst + 1 > r.cost b i (b.pos i) + ex then skip else f 0

private theorem allowed (r : Config) (b : Board) (p : Bool) (m : Move) (ex sp : Nat)
    (skip : Acc) (f : Nat → Acc) :
    oldW r b p m ex sp skip f =
      (if !permit r b p m ex sp then skip else f (payment r m)) := by
  unfold oldW permit payment
  dsimp only
  by_cases castle : m.castle=32
  · simp only [castle,bne_self_eq_false,beq_self_eq_true,Bool.and_true,if_false,Bool.false_eq_true]
    by_cases pin : (p && (m.id==4 || m.id==(if r.cm==1 then 7 else 0)))=true
    · simp only [pin,if_true,Bool.not_true,Bool.false_and,Bool.not_false]
    rw [if_neg pin]
    have ok := Bool.eq_false_iff.mpr pin
    simp only [ok,Bool.not_false,Bool.true_and]
    by_cases miss : r.tar[m.id]! = 64
    · simp [miss,Bool.toNat]
    simp only [bne_iff_ne,beq_iff_eq,Bool.and_eq_true,miss,not_false_eq_true,and_true,
      Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff,Bool.or_eq_false_iff,
      beq_eq_false_iff_ne,if_false]
    by_cases prom : m.pr ≠ 6 ∧ m.pr ≠ r.kind[m.id]!
    · obtain ⟨pr,k⟩ := prom
      simp [pr,k,miss]
    · simp [miss,prom,Bool.toNat,show (r.tar[m.id]! == 64)=false by simpa using miss]
  · simp [castle,Bool.toNat,show (m.castle==32)=false by simpa using castle]

def canonical (fn : Recurse) (r : Config) (u : Board) (p : Bool) (dom next : Int) (s : Acc) :=
  fn u p dom next (need r u p) (victimsAt r u) (forcedAt r u) s

def compared (fn : Recurse) (opt : Run) (x : Frame) (ex sp : Nat) (m : Move) (s : Acc) :=
  choose opt x ex sp m s (fun y => canonical fn opt.r y.b y.pending y.dom y.slack s)

def finalW (fn : Recurse) (r : Config) (b : Board) (p : Bool) (dom : Int)
    (m : Move) (s : Acc) (pay : Nat) (next : Int) :=
  if next<0 then s else
  let child := b.make m pay
  if child.check r.g 0 then s else canonical fn r child (p && m.castle==32) (dom-pay) next s

theorem compared_white (fn : Recurse) (opt : Run) (x : Frame)
    (ex sp : Nat) (m : Move) (s : Acc) (hc : x.c=0) :
    compared fn opt x ex sp m s =
      if !permit opt.r x.b x.pending m ex sp then s else
      finalW fn opt.r x.b x.pending x.dom m s (payment opt.r m) (nextW opt.r x.b m x.slack) := by
  have eq := allowed opt.r x.b x.pending m ex sp s
    (fun pay => finalW fn opt.r x.b x.pending x.dom m s pay (nextW opt.r x.b m x.slack))
  refine Eq.trans ?_ eq
  cases x
  rename_i b c w a depth pending dom slack
  cases cap : (m.cap<32 && (m.id<8 || opt.r.kind[m.id]! != 5 || opt.r.tar[m.id]! == 64)) <;>
  simp only at hc <;>
  simp only [compared,choose,Id.run,Id.bind_eq,Id.pure_eq,cap,Bool.false_eq_true,if_false,hc,beq_self_eq_true,if_true,
    show (0==1)=false by decide,Bool.false_or,oldW,nextW,finalW]
  <;> rfl

theorem compared_black (fn : Recurse) (opt : Run) (x : Frame)
    (ex sp : Nat) (m : Move) (s : Acc) (hc : x.c=1) :
    compared fn opt x ex sp m s =
      if m.cap<32 && opt.r.tar[m.cap]! != 64 then s else
      let next := nextB opt.r x.b m x.slack
      if next<0 then s else
      let child := x.b.make m 0
      if child.check opt.r.g 1 then s else canonical fn opt.r child x.pending x.dom next s := by
  cases x
  simp only at hc
  simp only [compared,choose,Id.run,Id.bind_eq,Id.pure_eq,hc,show (1==0)=false by decide,
    if_false,Bool.false_eq_true,beq_self_eq_true,Bool.true_or,Bool.and_true,nextB]
  by_cases h : m.castle=32 <;> simp [h]
