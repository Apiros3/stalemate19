import ProbeBridge
namespace BitSearch.Correct.Physical
open Chess.Cpp BitSearch.Fast
set_option maxHeartbeats 2800000
set_option maxRecDepth 45000

theorem gate_ext {a b : Gate} (h : ∀ k, a.follow k=b.follow k) : a=b := by
  classical
  cases a with
  | stop x =>
    cases b with
    | stop y => exact congrArg Gate.stop (h (fun _ _ _ _ z => z))
    | branch =>
      have bad : x={x with count:=x.count+1} := h (fun _ _ _ _ _ => {x with count:=x.count+1})
      have u := congrArg BitSearch.Acc.count bad
      simp at u
  | branch e s src dst x =>
    cases b with
    | stop y =>
      have bad : {y with count:=y.count+1}=y := h (fun _ _ _ _ _ => {y with count:=y.count+1})
      have u := congrArg BitSearch.Acc.count bad
      simp at u
    | branch a b l r y =>
      apply Classical.byContradiction
      intro ne
      have no : ¬Gate.branch a b l r y=Gate.branch e s src dst x := Ne.symm ne
      have bad := h (fun i j m n z => if Gate.branch i j m n z=Gate.branch e s src dst x then
        x else {x with count:=x.count+1})
      simp only [Gate.follow,if_pos rfl,if_neg no] at bad
      have u := congrArg BitSearch.Acc.count bad
      simp at u

def terminal (cfg : Config) (x : Frame) :=
  !x.b.check cfg.g 0 && !x.b.canMove cfg.g 0

def deck (cfg : Config) (x : Frame) (ex sp free : Nat) (acc : BitSearch.Acc) : Gate :=
  let b := x.b
  let rights : U := if b.flags &&& 12 != 0 then 0x2800000000000000 else 0
  let req := cfg.block &&& (~~~(b.b ||| rights))
  if pop req > x.a then .stop acc else
  let v := victimsAt cfg b
  let v := if x.pending then v ||| sq (if cfg.cm==1 then 5 else 3) else v
  let v := if x.c==1 then v ||| b.epBit else v
  let groups := originalGroups cfg.groups b rights v
  if groups.count>x.a || groups.extra>sp+free then .stop acc else
  let finish := fun m => if x.c==1 then
    Gate.branch ex sp (~~~0) (originalDest b m v free (sp+free) x.a groups) acc
    else if ex==0 && !x.pending then .branch ex sp (forcedAt cfg b) (~~~0) acc
    else .branch ex sp (~~~0) (~~~0) acc
  if free ≤ pop req then
    let m := Fast.masks cfg b sp x.pending req
    if pop m > free then .stop acc else finish m
  else finish 0

def expected (cfg : Config) (x : Frame) (a : BitSearch.Acc) : Gate :=
  if x.slack<0 then .stop a else
  let d := need cfg x.b x.pending
  let z := bump a
  if x.w < d || x.dom < 0 then .stop z else
  let ex := x.w-d
  let sp := min ex x.dom.toNat
  let caps := pop x.b.w - pop cfg.home
  if caps > x.a then .stop z else
  if x.c==0 && caps==0 && d==0 && terminal cfg x then .stop {z with status:=1} else
  if (x.c==0 && x.w==0) || (x.c==1 && x.a==0) then .stop z else
  deck cfg x ex sp (x.a-caps) z

theorem expected_eq (cfg : Config) (x : Frame) (a : BitSearch.Acc) :
    gate ⟨cfg,false,0⟩ x a = expected cfg x a := by
  apply gate_ext
  intro k
  rw [←gate_eq,check,head_normal]
  have dist (p : Prop) [Decidable p] (a b : Gate) :
      Gate.follow k (if p then a else b) = (if p then Gate.follow k a else Gate.follow k b) := by
    split <;> rfl
  have st (a : BitSearch.Acc) : Gate.follow k (.stop a) = a := rfl
  have act (e s : Nat) (src dst : U) (a : BitSearch.Acc) :
    Gate.follow k (.branch e s src dst a)=k e s src dst a := rfl
  simp only [normalHead,expected,terminal,deck,dist,st,act,bump,postVictim,postCache,postMust,
    oldMask_eq,blackMask_eq,Bool.and_assoc,Bool.false_and,Bool.false_eq_true,if_false,bne_self_eq_false]
  by_cases p : x.pending=true <;> by_cases c : (x.c==1)=true <;>
    simp only [p,c,if_true,if_false,Bool.false_eq_true]

#print axioms expected_eq
end BitSearch.Correct.Physical
