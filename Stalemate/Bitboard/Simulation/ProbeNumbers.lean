import Stalemate.Bitboard.Simulation.ProbeDecision
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp BitSearch.Fast
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

structure Summary where
  req : U
  victims : U
  groups : GroupInfo
  must : U

def summary (cfg : Config) (x : Frame) (sp free : Nat) : Summary :=
  let b := x.b
  let rights : U := if b.flags &&& 12 != 0 then 0x2800000000000000 else 0
  let req := cfg.block &&& (~~~(b.b ||| rights))
  let v := victimsAt cfg b
  let v := if x.pending then v ||| sq (if cfg.cm==1 then 5 else 3) else v
  let v := if x.c==1 then v ||| b.epBit else v
  let groups := originalGroups cfg.groups b rights v
  let m := if free ≤ pop req then Fast.masks cfg b sp x.pending req else 0
  ⟨req,v,groups,m⟩

def startMask (cfg : Config) (x : Frame) (ex : Nat) : U :=
  if x.c==1 then ~~~0 else if ex==0 && !x.pending then forcedAt cfg x.b else ~~~0

def endMask (p : Summary) (x : Frame) (sp free : Nat) : U :=
  if x.c==1 then originalDest x.b p.must p.victims free (sp+free) x.a p.groups else ~~~0

abbrev Summary.within (p : Summary) (a sp free : Nat) :=
  pop p.req ≤ a ∧ p.groups.count ≤ a ∧ p.groups.extra ≤ sp+free ∧ pop p.must ≤ free

private theorem finish (cfg : Config) (x : Frame) (ex sp free : Nat) (a : BitSearch.Acc)
    (req v forced : U) (groups : GroupInfo) :
    (if pop req > x.a then Gate.stop a else
     if groups.count>x.a || groups.extra>sp+free then Gate.stop a else
     let final := fun m => if x.c==1 then
       Gate.branch ex sp (~~~0) (originalDest x.b m v free (sp+free) x.a groups) a
       else if ex==0 && !x.pending then .branch ex sp (forcedAt cfg x.b) (~~~0) a
       else .branch ex sp (~~~0) (~~~0) a
     if free ≤ pop req then
       if pop forced > free then .stop a else final forced
     else final 0) =
    let p : Summary := ⟨req,v,groups,if free ≤ pop req then forced else 0⟩
    if p.within x.a sp free then
      Gate.branch ex sp (startMask cfg x ex) (endMask p x sp free) a else Gate.stop a := by
  have z : pop 0=0 := by decide
  by_cases a1 : pop req>x.a
  · simp [Summary.within,a1,Nat.not_le.mpr a1]
  by_cases a2 : groups.count>x.a
  · simp [Summary.within,a2,Nat.not_le.mpr a2]
  by_cases a3 : groups.extra>sp+free
  · simp [Summary.within,a3,Nat.not_le.mpr a3]
  have e1 := Nat.le_of_not_gt a1
  have e2 := Nat.le_of_not_gt a2
  have e3 := Nat.le_of_not_gt a3
  have splitMask (m : U) :
      (if x.c==1 then Gate.branch ex sp (~~~0) (originalDest x.b m v free (sp+free) x.a groups) a
       else if ex==0 && !x.pending then .branch ex sp (forcedAt cfg x.b) (~~~0) a
       else .branch ex sp (~~~0) (~~~0) a) =
      Gate.branch ex sp (startMask cfg x ex) (endMask ⟨req,v,groups,m⟩ x sp free) a := by
    unfold startMask endMask
    split
    · rfl
    · split <;> rfl
  by_cases enough : free ≤ pop req
  · by_cases no : pop forced > free
    · simp [a1,a2,a3,e1,e2,e3,enough,no,Summary.within,Nat.not_le.mpr no]
    · simp only [Summary.within,a1,if_false,e1,e2,e3,Bool.or_eq_true,decide_eq_true_eq,a2,a3,false_or,
        enough,if_true,no,Nat.le_of_not_gt no,true_and]
      exact splitMask _
  · simp only [Summary.within,a1,if_false,e1,e2,e3,Bool.or_eq_true,decide_eq_true_eq,a2,a3,false_or,
      enough,if_true,z,Nat.zero_le,true_and]
    exact splitMask _

theorem deck_eq (cfg : Config) (x : Frame) (ex sp free : Nat) (a : BitSearch.Acc) :
    deck cfg x ex sp free a =
    let p := summary cfg x sp free
    if p.within x.a sp free then
      Gate.branch ex sp (startMask cfg x ex) (endMask p x sp free) a else Gate.stop a := by
  let rights : U := if x.b.flags &&& 12 != 0 then 0x2800000000000000 else 0
  let req := cfg.block &&& (~~~(x.b.b ||| rights))
  let p := summary cfg x sp free
  exact finish cfg x ex sp free a req p.victims (Fast.masks cfg x.b sp x.pending req) p.groups

structure Counts (p : Summary) (t : Groups.Tests) : Prop where
  req : pop p.req = t.req.length
  count : p.groups.count = t.ngr
  extra : p.groups.extra = t.nextra
  must : pop p.must = t.needsmove.length

variable {cfg : Config} {x : Frame} {n : Node} {r : Chess.Cpp.Config}
  {v : Chess.Cpp.MemoDFS.Victim} {a : BitSearch.Acc} {cap sp : Nat}

theorem pass_iff (h : Counts (summary cfg x sp (n.a-cap)) (Chess.Cpp.masks r n cap sp))
    (ha : x.a=n.a) (hc : cap≤n.a) :
    (summary cfg x sp (n.a-cap)).within x.a sp (n.a-cap) ↔
      (Chess.Cpp.masks r n cap sp).pass n.a cap sp=true := by
  simp only [Groups.Tests.pass,decide_eq_true_eq,hc,true_and,Summary.within,h.req,h.count,
    h.extra,h.must,ha]
  rfl

#print axioms pass_iff
end BitSearch.Correct.Physical
