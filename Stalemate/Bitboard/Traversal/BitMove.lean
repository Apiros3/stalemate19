import Stalemate.Bitboard.Traversal.BitLayer

/-! Move loop of BitSearch.go exposed as a list of accepted child states. -/
namespace BitSearch.Correct

set_option maxHeartbeats 300000
set_option maxRecDepth 16000

structure Frame where
  b : Board
  c : Nat
  w : Nat
  a : Nat
  depth : Nat
  pending : Bool
  dom : Int
  slack : Int

def Frame.apply (x : Frame) (k : Worker) := k x.b x.c x.w x.a x.depth x.pending x.dom x.slack

def choose {α : Type} (opt : Run) (x : Frame) (ex sp : Nat) (m : Move)
    (skip : α) (accept : Frame → α) : α := Id.run do
        let ⟨b,c,w,a,depth,pending,doomed,slack⟩ := x
        let r := opt.r
        let i := m.id
        let fromSq := b.pos i
        let k := b.kind i
        let mut pay := 0
        let mut next := slack
        if c==0 then
          if m.castle != 32 then
            if !pending || m.castle  !=  (if r.cm==1 then 7 else 0) then return skip
          else
            if pending && (i==4 || i==(if r.cm==1 then 7 else 0)) then return skip
            if m.pr != 6 && r.tar[i]!  !=  64 && m.pr != r.kind[i]! then return skip
            if r.tar[i]! == 64 then
              if sp==0 then return skip
              pay := 1
            else if (!pending || fromSq  !=  r.tar[i]!) &&
                r.cost b i m.dst + 1 > r.cost b i fromSq + ex then return skip
          if m.cap<32 && (i<8 || r.kind[i]!  !=  5 || r.tar[i]! == 64) then
            next := next-r.value (b.kind m.cap) (b.pos m.cap)
        else
          if m.cap<32 && r.tar[m.cap]!  !=  64 then return skip
          let charge := if m.cap==32 then 2 else b.paid m.cap
          next := next+r.value (if m.pr==6 then k else m.pr) m.dst -
            r.value k fromSq - 1 - 2*(charge:Int)
          if m.castle != 32 then next := next+r.value 0 (rookTo m.dst)-r.value 0 (b.pos m.castle)
        if next < 0 then return skip
        let child := b.make m pay
        if child.check r.g c then return skip
        return accept ⟨child,1-c,w-(1-c),a-c,depth+1,
          pending && (c==1 || m.castle==32),doomed-pay,next⟩

abbrev Exit := MProd (Option Acc) Acc

def advance (a : Acc) : ForInStep Exit :=
  if a.status != 0 then .done ⟨some a,a⟩ else .yield ⟨none,a⟩

def body (opt : Run) (x : Frame) (ex sp : Nat) (lower : Worker)
    (m : Move) (out : Exit) : Id (ForInStep Exit) :=
  choose opt x ex sp m (.yield ⟨none,out.snd⟩)
    (fun y => advance (y.apply lower out.snd))

def result (x : Exit) : Acc := match x.fst with
  | none => x.snd
  | some a => a

theorem expand_eq (opt : Run) (x : Frame) (lower : Worker) (ex sp : Nat)
    (src dst : U) (acc : Acc) :
    expand opt x.b x.c x.w x.a x.depth x.pending x.dom x.slack lower ex sp src dst acc =
    result (forIn (m:=Id) (x.b.gen opt.r.g x.c src dst) ⟨none,acc⟩ (fun m z => body opt x ex sp lower m z)) := by
  cases x
  simp only [expand,Id.run,Id.bind_eq,Id.pure_eq,body,choose,Frame.apply,advance,result]
  rfl

theorem choose_natural {α β : Type} (opt : Run) (x : Frame) (ex sp : Nat) (m : Move)
    (skip : α) (accept : Frame → α) (f : α → β) :
    f (choose opt x ex sp m skip accept) =
    choose opt x ex sp m (f skip) (fun y => f (accept y)) := by
  cases x
  have distribute (p : Prop) [Decidable p] (a b : α) : f (if p then a else b) = (if p then f a else f b) := by split <;> rfl
  simp only [choose,Id.run,pure_bind,Id.bind_eq,Id.pure_eq,distribute]
#print axioms expand_eq
#print axioms choose_natural
end BitSearch.Correct
