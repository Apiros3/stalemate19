import Stalemate.Bitboard.Traversal.BitFileCheck
import Stalemate.Bitboard.Refinement.GateChunk
import Stalemate.Bitboard.Cache.CacheTransfer

/-! A call with the physical cache turned on takes one of three paths.
    It bypasses the cache, returns a hit, or continues with the new table.
    This decomposition uses the actual visit operation and leaves the
    implementation's choice of cache slot entirely unrestricted. -/
namespace BitSearch.Correct.Physical
open Chess.Cpp
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000

def frame (x : Frame) : Memo.Frame :=
  ⟨x.b,x.w,x.a,x.pending,x.dom.toNat,x.slack.toNat⟩

def consult (cfg : Config) (x : Frame) (a : BitSearch.Acc) :=
  Memo.access cfg.g (frame x) (a.count+1) a.tab

def allowedProbe (x : Frame) := 4 ≤ x.depth ∧ x.c = 0 ∧ x.slack ≤ 255 ∧ x.dom ≤ 15

open BitSearch.Fast

def Outcome (cfg : Config) (x : Frame) (a u : BitSearch.Acc) (f : BitSearch.Acc → BitSearch.Acc) :=
  u = f a ∨ (allowedProbe x ∧
    if (consult cfg x a).status=3 then u=bump a
    else u=f {a with tab:=(consult cfg x a).tab})

def active (cfg : Config) (x : Frame) (on : Bool)
    (ex sp free : Nat) (req rights : U) (k : Continuation) (v : U) (a : BitSearch.Acc) :=
  postVictim ⟨cfg,on,0⟩ x.b x.c x.w x.a x.depth x.pending x.dom x.slack ex sp free req rights
    (bump a) k v

theorem trial (cfg : Config) (x : Frame) (a : BitSearch.Acc) (zero : a.status=0)
    (ex sp free : Nat) (req rights : U) (k : Continuation) (v : U) :
    Outcome cfg x a (active cfg x true ex sp free req rights k v a)
      (active cfg x false ex sp free req rights k v) := by
  simp only [Outcome,active,postVictim,bump,Bool.true_and,Bool.false_and,Bool.false_eq_true,if_false]
  split
  · left; rfl
  · split
    · rename_i eligible
      right
      constructor
      · simpa [allowedProbe,and_assoc] using eligible
      · have eg : BitSearch.visit cfg.g x.b x.w x.a x.pending x.dom.toNat x.slack.toNat (a.count+1) a.tab = consult cfg x a := rfl
        rw [eg]
        split
        · rename_i hit
          have hh := hit
          rw [if_pos (beq_iff_eq.mpr hit)]
          have h := Memo.access_eq cfg.g (frame x) (a.count+1) a.tab
          change consult cfg x a = _ at h
          rw [h] at hh ⊢
          split at hh
          · rename_i ok; rw [if_pos ok,zero]
          · contradiction
        · rename_i miss
          have nh := miss
          rw [if_neg (fun h => nh (beq_iff_eq.mp h))]
          have e := Memo.miss (g:=cfg.g) (x:=frame x) (count:=a.count+1) (t:=a.tab) nh
          change consult cfg x a = _ at e
          rw [e,zero]
    · left; rfl

def head (cfg : Config) (x : Frame) (on : Bool) (k : Continuation) (a : BitSearch.Acc) :=
  normalHead ⟨cfg,on,0⟩ x.b x.c x.w x.a x.depth x.pending x.dom x.slack a k

def Outer (cfg : Config) (x : Frame) (a : BitSearch.Acc) (h : Bool → BitSearch.Acc → BitSearch.Acc) :=
  Outcome cfg x a (h true a) (h false)

variable {cfg : Config} {x : Frame} {a : BitSearch.Acc}

theorem wrap {b : Prop} [Decidable b] (f : BitSearch.Acc → BitSearch.Acc)
    {h : Bool → BitSearch.Acc → BitSearch.Acc}
    (good : Outer cfg x a h) :
    Outer cfg x a (fun on acc => if b then f acc else h on acc) := by
  by_cases hb : b
  · simp only [if_pos hb]; exact .inl rfl
  · simpa only [if_neg hb] using good

theorem both {b : Bool} {g h : Bool → BitSearch.Acc → BitSearch.Acc}
    (l : Outer cfg x a g) (r : Outer cfg x a h) :
    Outer cfg x a (fun on acc => if b then g on acc else h on acc) := by
  cases b
  · exact r
  · exact l

theorem skipped {h : Bool → BitSearch.Acc → BitSearch.Acc} (good : Outer cfg x a h) :
    Outer cfg x a (fun on acc => if (0:Nat) != 0 && acc.count ≥ 0 then {acc with status:=2} else h on acc) := by
  exact good

theorem cases_head (cfg : Config) (x : Frame) (k : Continuation)
    (a : BitSearch.Acc) (zero : a.status=0) :
    Outcome cfg x a (head cfg x true k a) (head cfg x false k) := by
  let b := x.b
  let d := need cfg b x.pending
  let ex := x.w-d
  let sp := min ex x.dom.toNat
  let caps := pop b.w - pop cfg.home
  let rights : U := if b.flags &&& 12 != 0 then 0x2800000000000000 else 0
  let req := cfg.block &&& (~~~(b.b ||| rights))
  let v := victimsAt cfg b
  let call := fun u on => active cfg x on ex sp (x.a-caps) req rights k u
  let tail := fun u on acc => if x.c==1 then call (u ||| b.epBit) on acc else call u on acc
  let run := fun on acc => if x.pending then
      tail (v ||| sq (if cfg.cm==1 then 5 else 3)) on acc else tail v on acc
  have go (u) : Outer cfg x a (call u) := trial cfg x a zero _ _ _ _ _ k u
  have lhs (u) : Outer cfg x a (tail u) :=
    both (g:=call (u ||| b.epBit)) (h:=call u) (b:=x.c==1) (go _) (go _)
  have rhs : Outer cfg x a run :=
    both (g:=tail (v ||| sq (if cfg.cm==1 then 5 else 3))) (h:=tail v) (b:=x.pending)
      (lhs _) (lhs _)
  have a1 := wrap (b:=pop req>x.a) bump rhs
  have a2 := wrap (b:=((x.c==0 && x.w==0) || (x.c==1 && x.a==0))=true) bump a1
  have a3 := wrap (b:=(x.c==0 && caps==0 && d==0 && !b.check cfg.g 0 && !b.canMove cfg.g 0)=true)
    (fun t => {bump t with status:=1}) a2
  have a4 := wrap (b:=caps>x.a) bump a3
  have a5 := wrap (b:=(x.w < d || x.dom < 0)=true) bump a4
  exact wrap (b:=x.slack<0) id (skipped a5)
def cont (cfg : Config) (x : Frame) : Nat → Continuation
  | 0 => fun _ _ _ _ a => a
  | f+1 => fun ex sp src dst a =>
      Correct.visit (BitSearch.go ⟨cfg,true,0⟩ f)
        (Correct.children ⟨cfg,false,0⟩ x ex sp src dst) a

theorem probe (cfg : Config) (x : Frame) (f : Nat) (a : BitSearch.Acc) (zero : a.status=0) :
    Outcome cfg x a (x.apply (BitSearch.go ⟨cfg,true,0⟩ f) a)
      (fun t => (gate ⟨cfg,false,0⟩ x t).follow (cont cfg x f)) := by
  have no (t : BitSearch.Acc) :
      (gate ⟨cfg,false,0⟩ x t).follow (cont cfg x f) = head cfg x false (cont cfg x f) t := by
    rw [←gate_eq,Correct.check,head_normal]; rfl
  have yes : x.apply (BitSearch.go ⟨cfg,true,0⟩ f) a = head cfg x true (cont cfg x f) a := by
    have one : x.apply (BitSearch.go ⟨cfg,true,0⟩ f) a =
        (gate ⟨cfg,true,0⟩ x a).follow (cont cfg x f) := by
      rw [next_level]; cases f <;> rfl
    rw [one,←gate_eq,Correct.check,head_normal]; rfl
  rw [yes,funext no]
  exact cases_head cfg x _ a zero

#print axioms probe
end BitSearch.Correct.Physical
