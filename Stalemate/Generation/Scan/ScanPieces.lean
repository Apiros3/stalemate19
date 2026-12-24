import Stalemate.Constructive.Lists
import Stalemate.Generation.Placement.PlacementPieces
/-! Executable officer recursion for the candidate generator. The predicates in State
    are accompanied by their decision procedures, so that the very same
    update functions are used by the traversal and its proof. -/
namespace Chess.Generator.Scan
open Kind Ledger Endpoint Reconstruct Branch Cpp

scoped instance dNear (s t : Sq) : Decidable (Near s t) := by unfold Near; infer_instance
scoped instance dNearby (z : Kind) (s t : Sq) : Decidable (Nearby z s t) := by
  unfold Nearby; infer_instance
scoped instance dScreen (p : Sq → Prop) [DecidablePred p] (k s : Sq) :
    Decidable (Endpoint.Screen p k s) := by unfold Endpoint.Screen; infer_instance
scoped instance dIgnore (p : Sq → Prop) [DecidablePred p] (k s : Sq) (z : Kind) :
    Decidable (MayIgnore p k s z) := by unfold MayIgnore Slanted; infer_instance
scoped instance dCostly (t : Sq) : Decidable (costly t) := by unfold costly; infer_instance

def countD (p : Mask) [DecidablePred p] : Int :=
  (squares.map fun s => if p s then (1:Int) else 0).sum

@[simp] theorem countD_eq (p : Mask) [DecidablePred p] : countD p = count p := rfl

def capD (p : Mask) [DecidablePred p] := countD fun t => p t ∧ t.2<6
def taxD (p : Mask) [DecidablePred p] := countD fun t => p t ∧ costly t
@[simp] theorem capD_eq (p : Mask) [DecidablePred p] : capD p = cap p := countD_eq _
@[simp] theorem taxD_eq (p : Mask) [DecidablePred p] : taxD p = surcharge p := countD_eq _

structure Run where
  s : State
  occ : DecidablePred s.occ
  req : DecidablePred s.req
  maybe : DecidablePred s.maybe
  caps : DecidablePred s.caps

namespace Run
attribute [scoped instance] occ req maybe caps
variable (x : Run)

def pick := bitOrder.find? (fun t => decide (x.s.req t))
def size := countD x.s.req
def save := min (capD x.s.caps) (countD (fun t => x.s.req t ∧ x.s.caps t) + x.s.w - x.size)
def slack : Int := x.s.w - max x.size (x.s.h + x.s.a - 9)
def check (d : Nat) : Bool :=
  decide (x.size ≤ x.s.m ∧ x.s.h + x.s.a - x.s.m < 9 ∧
    x.s.h + x.s.a + x.s.d + capD x.s.caps - x.s.w - x.save ≤ 9 ∧
    (d:Int) + capD x.s.caps + taxD x.s.caps ≤ 9 + 2*x.save)

@[simp] theorem pick_eq : x.pick=x.s.pick := by unfold pick State.pick; congr 1; funext u; congr 1
@[simp] theorem size_eq : x.size=x.s.r := by
  unfold size
  rw [Subsingleton.elim x.req x.s.reqDec]
  rfl
@[simp] theorem save_eq : x.save=x.s.save := by
  unfold save
  rw [size_eq,Subsingleton.elim x.caps x.s.capsDec,Subsingleton.elim x.req x.s.reqDec]
  rfl
@[simp] theorem slack_eq : x.slack=x.s.slack := by rw [slack,size_eq]; rfl
@[simp] theorem check_eq (d : Nat) : x.check d=true ↔ Passes x.s d := by
  simp only [check,decide_eq_true_eq,size_eq,capD_eq,taxD_eq,save_eq]
  rw [Subsingleton.elim x.caps x.s.capsDec]
  exact ⟨fun ⟨a,b,c,e⟩ => ⟨a,b,c,e⟩, fun p => ⟨p.req,p.lost,p.shared,p.expensive⟩⟩

def drop (i : Sq) : Run := ⟨x.s.drop i,x.occ,x.req,x.maybe,x.caps⟩
scoped instance dFill (p : Mask) [DecidablePred p] (t : Sq) :
    DecidablePred (fill p t) := fun _ => by unfold fill; infer_instance
scoped instance dUpdate (p r : Mask) [DecidablePred p] [DecidablePred r] (k t : Sq) (z : Kind) :
    DecidablePred (updateReq p r k t z) := fun _ => by unfold updateReq; infer_instance

def put (cs : Option Bool) (k i t : Sq) : Run :=
  ⟨x.s.put cs k i t, dFill x.s.occ t, dUpdate x.s.occ x.s.req k t (baseKind i.1),
    fun u => by simp only [State.put]; infer_instance,
    fun u => by simp only [State.put]; infer_instance⟩

def branches (cs : Option Bool) (k : Sq) : List Run :=
  let u := x.pick
  let lost := if u=none then x.s.act.head?.toList.map x.drop else []
  if x.slack<0 then lost else
  lost ++ x.s.act.flatMap fun i =>
    squares.flatMap fun t =>
      if ((u=none ∧ x.s.act.head?=some i) ∨ u=some t) ∧ ¬x.s.occ t ∧ t≠refSquare cs i ∧
          (fare cs i t : Int) ≤ min (x.s.w:Int) (x.slack+1) then
        let z := x.put cs k i t
        if z.size ≤ min ((x.s.w:Int)-fare cs i t) (x.s.a-1) then [z] else []
      else []

def walk (cs : Option Bool) (k : Sq) (d : Nat) : Nat → Run → List Run
  | 0, _ => []
  | fuel+1, y =>
    if y.s.act=[] ∨ y.s.w=0 then
      if y.pick=none then [y] else []
    else if y.check d then
      (y.branches cs k).flatMap (walk cs k d fuel)
    else []

variable {cs : Option Bool} {k i t : Sq} {d : Nat} {s r : State}

theorem decrease {xs : List Sq} (hi : i ∈ xs) :
    (xs.erase i).length < xs.length := by
  rw [List.finite_length_erase_of_mem hi]
  have := List.length_pos_of_mem hi
  omega

theorem cover (p : Pieces cs k d s r) :
    ∀ (y : Run) (fuel : Nat), y.s=s → s.act.length<fuel →
      ∃ z ∈ walk cs k d fuel y, z.s=r := by
  induction p with
  | stop last no =>
    rintro y (_|m) eq room
    · exfalso; omega
    subst_vars
    have empty : y.pick=none := by
      rw [pick,List.find?_eq_none]
      intro a _
      exact fun pos => no a (of_decide_eq_true pos)
    unfold State.finish at last
    rw [walk,if_pos last,if_pos empty]
    exact ⟨_,List.mem_cons_self,rfl⟩
  | @lost s r i live cuts no head _ ih =>
    rintro y (_|m) eq room
    · exfalso; omega
    subst s
    have hi := List.mem_of_mem_head? (show i ∈ y.s.act.head? from head)
    have less : (y.s.drop i).act.length < m := by
      have a := decrease hi
      simp only [State.drop]; omega
    obtain ⟨z,hz,e⟩ := ih (y.drop i) m rfl less
    unfold State.finish at live
    rw [walk,if_neg live,if_pos ((check_eq _ _).mpr cuts)]
    refine ⟨z,List.mem_flatMap.mpr ⟨y.drop i,?_,hz⟩,e⟩
    simp only [branches,pick_eq,no,head,if_true,Option.toList_some,List.map_cons,List.map_nil]
    split
    · exact List.mem_cons_self
    · exact List.mem_append_left _ List.mem_cons_self
  | @place s r i t live cuts slack active order square free away afford next _ ih =>
    rintro y (_|m) eq room
    · exfalso; omega
    subst s
    have less : (y.s.put cs k i t).act.length < m := by
      have a := decrease active
      simp only [State.put]; omega
    obtain ⟨z,hz,e⟩ := ih (y.put cs k i t) m rfl less
    unfold State.finish at live
    rw [walk,if_neg live,if_pos ((check_eq _ _).mpr cuts)]
    refine ⟨z,List.mem_flatMap.mpr ⟨y.put cs k i t,?_,hz⟩,e⟩
    simp only [branches,pick_eq,slack_eq,if_neg (Int.not_lt.mpr slack)]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,active,
      List.mem_flatMap.mpr ⟨t,square,?_⟩⟩)
    rw [if_pos (And.intro order (And.intro free (And.intro away afford))),size_eq]
    change y.put cs k i t ∈ if (y.s.put cs k i t).r ≤ _ then _ else _
    rw [if_pos next]
    exact List.mem_cons_self

#print axioms cover
end Run
end Chess.Generator.Scan
