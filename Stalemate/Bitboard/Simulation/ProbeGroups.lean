import Stalemate.Bitboard.Simulation.ProbeMasks
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger Chess.Groups BitSearch.Fast
set_option maxHeartbeats 1800000
set_option maxRecDepth 45000

def filled (b : BitSearch.Board) (kind : Nat) :=
  match kind with
  | 2 => (b.bi ||| b.qu) &&& b.b
  | 0 => ((b.ro ||| b.qu) &&& b.b) ||| credit b
  | _ => b.b ||| credit b

abbrev Totals := MProd U (MProd Nat Nat)

def visitGroup (b : BitSearch.Board) (victims : U) (g : BitSearch.Group) (z : Totals) :
    Id (ForInStep Totals) :=
  if g.opts &&& filled b g.kind != 0 then .yield z else
  if g.opts &&& victims == 0 then .yield ⟨z.fst ||| g.opts,z.snd.fst+1,z.snd.snd+1⟩
  else .yield ⟨z.fst ||| g.opts,z.snd.fst,z.snd.snd+1⟩

def addGroup (b : BitSearch.Board) (v : U) (z : Totals) (g : BitSearch.Group) : Totals :=
  if g.opts &&& filled b g.kind != 0 then z else
  ⟨z.fst ||| g.opts,z.snd.fst+(g.opts &&& v == 0).toNat,z.snd.snd+1⟩

def collectGroups (b : BitSearch.Board) (v : U) (gs : List BitSearch.Group) (z : Totals) :=
  gs.foldl (addGroup b v) z

def finishGroups (z : Totals) : GroupInfo := ⟨z.snd.snd,z.snd.fst,z.fst⟩

theorem asList (b : BitSearch.Board) (v : U) (gs : Array BitSearch.Group) :
    originalGroups gs b (credit b) v =
      finishGroups (collectGroups b v gs.toList ⟨0,0,0⟩) := by
  have raw : originalGroups gs b (credit b) v =
      finishGroups (forIn (m:=Id) gs (⟨0,0,0⟩ : Totals) (visitGroup b v)) := rfl
  have cast : visitGroup b v =
      fun g z => (ForInStep.yield (addGroup b v z g) : Id (ForInStep Totals)) := by
    funext g z
    unfold visitGroup addGroup
    split
    · rfl
    · cases g.opts &&& v == 0 <;> rfl
  rw [raw,←Array.forIn_toList,cast,List.forIn_yield_eq_foldl]
  rfl

variable {u : U} {ys : List Sq} {b : BitSearch.Board} {p : Pos} {gs : List BitSearch.Group}
    {hs : List Chess.Groups.Group}

def Signal (b : BitSearch.Board) (p : Pos) :=
  ∀ g h, GroupRep g h → Shows (filled b g.kind) (standing p h.kind)

theorem group_totals (signal : Signal b p) (lost : Lists u ys) (rows : Paired gs hs) (z : Totals) :
    let out := collectGroups b u gs z
    let groups := unmet p hs
    out.snd.snd=z.snd.snd+groups.length ∧
    out.snd.fst=z.snd.fst+(uncovered ys groups).length ∧
    (∀ s∈squares, bit out.fst (index s)=true ↔ bit z.fst (index s)=true ∨
      s∈groups.flatMap Chess.Groups.Group.opt) := by
  induction rows generalizing z with
  | nil => simp [collectGroups,unmet,uncovered]
  | @cons g h gs hs pair _ ih =>
    have options : Lists g.opts h.opt := fun s hs => by rw [pair.opts _ hs,decide_eq_true_eq]
    have stands := options.overlap pair.on (signal _ _ pair)
    have possible := options.overlap pair.on lost.toContains
    have taken : (g.opts &&& u == 0) = (!h.opt.any ys.contains) := by
      rw [←possible];simp [bne]
    have next := ih (addGroup b u z g)
    simp only [collectGroups,unmet,uncovered,List.foldl_cons] at next ⊢
    obtain ⟨count,extra,dests⟩ := next
    rw [count,extra]
    simp only [addGroup,stands,taken,List.filter_cons]
    cases live : h.opt.any (standing p h.kind) with
    | true =>
      simp only [if_true,Bool.not_true,Bool.false_eq_true,if_false]
      simp only [addGroup,stands,live,if_true] at dests
      exact ⟨trivial,trivial,dests⟩
    | false =>
      simp only [Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,List.filter_cons,
        List.flatMap_cons]
      refine ⟨by omega,?_,?_⟩
      · cases available : h.opt.any ys.contains <;> simp <;> omega
      · intro s hs'
        have hit := dests s hs'
        simp only [addGroup,stands,taken,live,Bool.false_eq_true,if_false] at hit
        rw [hit,bit_or,Bool.or_eq_true,options _ hs',List.mem_append,or_assoc]

theorem conditions (signal : Signal b p) (lost : Lists u ys) {gs : Array BitSearch.Group}
    (rows : Paired gs.toList hs) :
    let out := originalGroups gs b (credit b) u
    let groups := unmet p hs
    out.count=groups.length ∧ out.extra=(uncovered ys groups).length ∧
      Lists out.dests (groups.flatMap Chess.Groups.Group.opt) := by
  have e := group_totals signal lost rows ⟨0,0,0⟩
  rw [asList]
  simpa only [finishGroups,Nat.zero_add,Lists,bit_z,Bool.false_eq_true,false_or] using e

#print axioms conditions
end BitSearch.Correct.Physical
