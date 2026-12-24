import Stalemate.Constructive.Bits
import Stalemate.Bitboard.Refinement.GateChunk
namespace BitSearch.Fast
open BitSearch.Correct
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

def extraSrc (c : Nat) (p : Bool) (ex sp : Nat) (vic : U) : U :=
  if c==0 && sp==0 && !p && ex != 0 then ~~~vic else ~~~0
def extraDst (c : Nat) (b : Board) (vic : U) : U :=
  if c==1 then ~~~b.w ||| vic else ~~~0

def adjust (r : Config) (b : Board) (c : Nat) (p : Bool) (k l : Continuation) :=
  ∀ ex sp src dst (s : Acc), s.status=0 →
    k ex sp (src &&& extraSrc c p ex sp (victimsAt r b)) (dst &&& extraDst c b (victimsAt r b)) s =
    l ex sp src dst s

def newMust (b : Board) (c a : Nat) (p : Bool) (ex sp free : Nat)
    (vic forced victims : U) (groups : GroupInfo) (act : Continuation)
    (result : Acc) (must : U) :=
  let src := if c==0 && ex==0 && !p then forced else if c==0 && sp==0 && !p then ~~~vic else ~~~0
  let dst := if c==1 then blackMask b must victims free (sp+free) a groups &&& (~~~b.w ||| vic) else ~~~0
  act ex sp src dst result

theorem newMust_eq (r : Config) (b : Board) (c a : Nat) (p : Bool) (ex sp free : Nat)
    (victims : U) (groups : GroupInfo) (k l : Continuation)
    (s : Acc) (must : U) (hc : c=0 ∨ c=1) (hs : s.status=0)
    (h : adjust r b c p k l) :
    newMust b c a p ex sp free (victimsAt r b) (forcedAt r b) victims groups k s must =
    postMust r b c a p ex sp free victims groups l s must := by
  have hh := fun src dst => h ex sp src dst s hs
  have all (x : U) : x &&& (~~~0) = x := UInt64.finite_and_neg_one
  have all' (x : U) : (~~~0) &&& x = x := by rw [UInt64.and_comm,all]
  rcases hc with rfl|rfl
  · simp only [newMust,postMust,←hh]
    cases p <;> by_cases e : ex=0 <;>
      simp [extraSrc,extraDst,all,all',-UInt64.and_neg_one,-UInt64.neg_one_and,UInt64.finite_and_neg_one,UInt64.finite_neg_one_and,e]
  · simp only [newMust,postMust,oldMask_eq,←hh,extraSrc,extraDst,
      show (1==0)=false by decide,beq_self_eq_true,Bool.false_and,Bool.false_eq_true,if_false,if_true,all]

def newCache (r : Config) (b : Board) (c a : Nat) (p : Bool)
    (ex sp free : Nat) (vic forced req victims : U) (groups : GroupInfo) (act : Continuation)
    (result : Acc) :=
  let must := if free ≤ pop req then mustMove r b sp p 64 req 0 else 0
  if pop must > free then result else newMust b c a p ex sp free vic forced victims groups act result must

theorem newCache_eq (r : Config) (b : Board) (c a : Nat) (p : Bool)
    (ex sp free : Nat) (req victims : U) (groups : GroupInfo) (k l : Continuation)
    (s : Acc) (hc : c=0 ∨ c=1) (hs : s.status=0)
    (h : adjust r b c p k l) (hm : r.missing.toNat < 65536) :
    newCache r b c a p ex sp free (victimsAt r b) (forcedAt r b) req victims groups k s =
    postCache r b c a p ex sp free req victims groups l s := by
  have e := fun must => newMust_eq r b c a p ex sp free victims groups k l s must hc hs h
  unfold newCache postCache
  split <;> simp only [e,must_eq r b sp p hm,show pop 0=0 by decide,gt_iff_lt,Nat.not_lt_zero,if_false]

def newVictim (opt : Run) (b : Board) (c w a depth : Nat) (p : Bool) (dom slack : Int)
    (ex sp free : Nat) (vic forced req rights : U) (acc : Acc) (act : Continuation) (v : U) :=
  let r := opt.r
  let groups := inspect r.groups ((b.bi ||| b.qu) &&& b.b) (((b.ro ||| b.qu) &&& b.b) ||| rights)
    (b.b ||| rights) v r.groups.size 0 0 0
  if groups.count>a || groups.extra>sp+free then acc else
  let result := if opt.cache && depth≥4 && c==0 && slack≤255 && dom≤15 then
      mark r.g b w a p dom.toNat slack.toNat acc.count acc.tab
    else acc
  if result.status==3 then {result with status:=0} else
    newCache r b c a p ex sp free vic forced req v groups act result

theorem newVictim_eq (opt : Run) (b : Board) (c w a depth : Nat) (p : Bool) (dom slack : Int)
    (ex sp free : Nat) (req rights : U) (s : Acc) (k l : Continuation) (v : U)
    (hc : c=0 ∨ c=1) (hs : s.status=0)
    (h : adjust opt.r b c p k l) (hm : opt.r.missing.toNat < 65536) :
    newVictim opt b c w a depth p dom slack ex sp free (victimsAt opt.r b) (forcedAt opt.r b)
      req rights s k v =
    postVictim opt b c w a depth p dom slack ex sp free req rights s l v := by
  simp only [newVictim,postVictim,inspect_eq,mark_eq]
  split
  · rfl
  split
  · split
    · rfl
    · rename_i no
      apply newCache_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc _ h hm
      let f : Memo.Frame := ⟨b,w,a,p,dom.toNat,slack.toNat⟩
      have miss : (Memo.access opt.r.g f s.count s.tab).status ≠ 3 := by simpa using no
      exact congrArg Acc.status (Memo.miss miss)
  · rw [if_neg (by simp [hs])]
    exact newCache_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hs h hm

def newHead (opt : Run) (b : Board) (c w a depth : Nat) (p : Bool) (dom slack : Int)
    (d : Nat) (vic forced : U) (acc : Acc) (act : Continuation) :=
  if slack<0 then acc else
  if opt.cutoff != 0 && acc.count ≥ opt.cutoff then {acc with status:=2} else
  let r := opt.r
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
  let v := vic ||| (if p then sq (if r.cm==1 then 5 else 3) else 0)
               ||| (if c==1 then b.epBit else 0)
  newVictim opt b c w a depth p dom slack ex sp (a-caps) vic forced req rights z act v

theorem newHead_eq (opt : Run) (b : Board) (c w a depth : Nat) (p : Bool) (dom slack : Int)
    (s : Acc) (k l : Continuation) (hc : c=0 ∨ c=1) (hs : s.status=0)
    (h : adjust opt.r b c p k l) (hm : opt.r.missing.toNat < 65536) :
    newHead opt b c w a depth p dom slack (need opt.r b p)
      (victimsAt opt.r b) (forcedAt opt.r b) s k =
    headCheck opt b c w a depth p dom slack s l := by
  rw [head_normal]
  have hv := fun ex sp free req rights v =>
    newVictim_eq opt b c w a depth p dom slack ex sp free req rights
      {s with count:=s.count+1} k l v hc hs h hm
  simp only [newHead,normalHead,hv]
  cases p <;> cases c==1 <;> simp only [Bool.false_eq_true,if_false,if_true,UInt64.or_zero]
#print axioms newHead_eq
end BitSearch.Fast
