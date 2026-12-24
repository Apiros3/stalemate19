import Stalemate.Constructive.Bits
import Stalemate.Bitboard.Engine.StreamingSearch
namespace BitSearch.Fast
set_option maxHeartbeats 600000

/-- Original group computation in BitSearch.go, returning its three locals. -/
def originalGroups (groups : Array Group) (b : Board) (rights victims : U) : GroupInfo := Id.run do
  let mut dests : U := 0
  let mut ngr := 0
  let mut extra := 0
  for g in groups do
    let standing := match g.kind with
      | 2 => (b.bi ||| b.qu) &&& b.b
      | 0 => ((b.ro ||| b.qu) &&& b.b) ||| rights
      | _ => b.b ||| rights
    if g.opts &&& standing != 0 then continue
    ngr := ngr+1
    dests := dests ||| g.opts
    if g.opts &&& victims == 0 then extra := extra+1
  return ⟨ngr,extra,dests⟩

def originalDest (b : Board) (must victims : U) (free budget a : Nat) (groups : GroupInfo) : U := Id.run do
  let mut dst : U := ~~~0
  if free == pop must then dst := b.w ||| must ||| b.epBit
  if groups.count == a then dst := dst &&& groups.dests
  if groups.extra == budget then dst := dst &&& (groups.dests ||| victims)
  return dst

private abbrev Fields := MProd U (MProd Nat Nat)
private def finish (z : Fields) : GroupInfo := ⟨z.snd.snd,z.snd.fst,z.fst⟩

private def takeOne (diag axes any victims : U) (g : Group) (z : Fields) : Fields :=
  let standing := if g.kind==2 then diag else if g.kind==0 then axes else any
  if g.opts &&& standing != 0 then z
  else ⟨z.fst ||| g.opts,z.snd.fst+(g.opts &&& victims == 0).toNat,z.snd.snd+1⟩

private theorem commute (diag axes any victims : U) (g h : Group) (z : Fields) :
    takeOne diag axes any victims g (takeOne diag axes any victims h z) =
    takeOne diag axes any victims h (takeOne diag axes any victims g z) := by
  unfold takeOne
  dsimp only
  generalize (if g.kind==2 then diag else if g.kind==0 then axes else any) = ga
  generalize (if h.kind==2 then diag else if h.kind==0 then axes else any) = ha
  split <;> split <;> try rfl
  dsimp only
  rw [UInt64.or_assoc,UInt64.or_assoc,UInt64.or_comm h.opts g.opts,
      Nat.add_assoc z.snd.fst,Nat.add_assoc z.snd.fst,Nat.add_comm (h.opts &&& victims == 0).toNat]

private def collect (diag axes any victims : U) (gs : List Group) (z : Fields) :=
  gs.foldl (fun a g => takeOne diag axes any victims g a) z

private theorem collect_comm (diag axes any victims : U) (gs : List Group) (g : Group) (z : Fields) :
    collect diag axes any victims gs (takeOne diag axes any victims g z) =
    takeOne diag axes any victims g (collect diag axes any victims gs z) := by
  induction gs generalizing z with
  | nil => rfl
  | cons h hs ih =>
    simp only [collect,List.foldl_cons] at ih ⊢
    rw [commute _ _ _ _ h g,ih]

private theorem reversed (gs : Array Group) (diag axes any victims : U)
    (j : Nat) (le : j≤gs.size) (z : Fields) :
    inspect gs diag axes any victims j z.snd.snd z.snd.fst z.fst =
      finish (collect diag axes any victims (gs.toList.take j) z) := by
  induction j generalizing z with
  | zero => simp only [List.take_zero];rfl
  | succ j ih =>
    have lt : j<gs.size := le
    have hl : j<gs.toList.length := by simpa using lt
    let a := takeOne diag axes any victims gs[j] z
    have step : inspect gs diag axes any victims (j+1) z.snd.snd z.snd.fst z.fst =
        inspect gs diag axes any victims j a.snd.snd a.snd.fst a.fst := by
      rw [inspect,getElem!_pos gs j lt]
      unfold a takeOne
      dsimp only
      generalize (if gs[j].kind==2 then diag else if gs[j].kind==0 then axes else any) = ga
      split <;> rfl
    rw [step,ih (by omega),List.take_succ_eq_append_getElem hl,Array.getElem_toList lt,
      show a=takeOne diag axes any victims gs[j] z from rfl,collect_comm]
    simp only [collect,List.foldl_append,List.foldl_cons,List.foldl_nil]

private def oldBody (b : Board) (rights victims : U) (g : Group) (z : Fields) :
    Id (ForInStep Fields) :=
  let standing := match g.kind with
    | 2 => (b.bi ||| b.qu) &&& b.b
    | 0 => ((b.ro ||| b.qu) &&& b.b) ||| rights
    | _ => b.b ||| rights
  if g.opts &&& standing != 0 then .yield z else
  if g.opts &&& victims == 0 then .yield ⟨z.fst ||| g.opts,z.snd.fst+1,z.snd.snd+1⟩
  else .yield ⟨z.fst ||| g.opts,z.snd.fst,z.snd.snd+1⟩

private theorem one_eq (b : Board) (rights victims : U) :
    oldBody b rights victims =
      fun g z => (ForInStep.yield (takeOne ((b.bi ||| b.qu) &&& b.b)
      (((b.ro ||| b.qu) &&& b.b) ||| rights) (b.b ||| rights) victims g z) :
      Id (ForInStep Fields)) := by
  funext g z
  unfold oldBody takeOne
  have e : (match g.kind with
    | 2 => (b.bi ||| b.qu) &&& b.b
    | 0 => ((b.ro ||| b.qu) &&& b.b) ||| rights
    | _ => b.b ||| rights) =
    (if g.kind==2 then (b.bi ||| b.qu) &&& b.b
      else if g.kind==0 then ((b.ro ||| b.qu) &&& b.b) ||| rights
      else b.b ||| rights) := by
    generalize g.kind = k
    split <;> try rfl
    rename_i h₂ h₀
    exact ((if_neg (fun h => h₂ (beq_iff_eq.mp h))).trans
      (if_neg (fun h => h₀ (beq_iff_eq.mp h)))).symm
  rw [e]
  dsimp only
  generalize (if g.kind==2 then (b.bi ||| b.qu) &&& b.b
      else if g.kind==0 then ((b.ro ||| b.qu) &&& b.b) ||| rights
      else b.b ||| rights) = ga
  split
  · rfl
  · cases g.opts &&& victims == 0 <;> rfl

theorem inspect_eq (groups : Array Group) (b : Board) (rights victims : U) :
    inspect groups ((b.bi ||| b.qu) &&& b.b) (((b.ro ||| b.qu) &&& b.b) ||| rights)
      (b.b ||| rights) victims groups.size 0 0 0 = originalGroups groups b rights victims := by
  have raw : originalGroups groups b rights victims =
      finish (forIn (m:=Id) groups (⟨0,0,0⟩ : Fields) (oldBody b rights victims)) := by rfl
  rw [raw,←Array.forIn_toList,one_eq,List.forIn_yield_eq_foldl]
  have same := reversed groups ((b.bi ||| b.qu) &&& b.b) (((b.ro ||| b.qu) &&& b.b) ||| rights)
      (b.b ||| rights) victims groups.size (Nat.le_refl _) ⟨0,0,0⟩
  rw [List.take_of_length_le (by simp)] at same
  exact same

theorem blackMask_eq (b : Board) (must victims : U) (free budget a : Nat) (groups : GroupInfo) :
    blackMask b must victims free budget a groups =
      originalDest b must victims free budget a groups := by
  simp only [blackMask,originalDest,Id.run,pure_bind]
  have all : ∀ x : U, x &&& (~~~0) = x := fun _ => UInt64.finite_and_neg_one
  cases free == pop must <;> cases groups.count == a <;> cases groups.extra == budget <;>
    simp only [all,Bool.false_eq_true,if_false,if_true] <;> rfl

#print axioms inspect_eq
#print axioms blackMask_eq
end BitSearch.Fast
