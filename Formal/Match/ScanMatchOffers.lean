import ScanMatchJobs
import VFastGrid
/-! A finite list of matching payments, with one BFS table for all
missing White identities. A tag is either an original officer or pawn,
or the single promotion slot. -/
namespace Chess.Post.Match.Scan
open Ledger Kind Cpp Cpp.Survivor Endpoint Generator.Cpp Reconstruct
open scoped Chess.Generator.Scan.Geo Chess.Generator.Scan
variable {row : Raw} {a : Pay} {t j : Request} {x : Sq} {ts : List Request}
  {w z b W Z B : Nat}

open Cpp.Victim.Exec

def candidates : List (Kind × Tag) :=
  (origins.map fun i => (if i.2=1 then pawn else baseKind i.1,some i)) ++
    [queen,rook,bishop,knight].map fun z => (z,none)

theorem candidates_mem {x : Sq} {z : Kind} {o : Tag} (legal : authentic x z o) :
    (z,o)∈candidates := by
  cases o with
  | none =>
    simp [candidates]
    rcases legal with rfl|rfl|rfl|rfl <;> simp
  | some i =>
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨i,legal.1,?_⟩
    rcases legal.2 with ⟨h,rfl⟩|⟨h,rfl,_⟩ <;> simp [h]

def names (row : Raw) : List (Option Sq) :=
  none :: (origins.filter fun i => decide (getF row (index i)<0)).map some

theorem names_mem {z : Kind} {o : Tag} {v : Option Sq} (ok : route row x z o v) :
    v∈names row := by
  cases v with
  | none => exact List.mem_cons_self
  | some i =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨i,List.mem_filter.mpr ⟨ok.2.2.1,decide_eq_true ok.2.2.2⟩,rfl⟩)

def rates (row : Raw) :=
  bfs (modeOf row) (fun _ => Victim.stationary (rowTargets row) (getF row 17))

def payment (d : Deaths.Table) (x : Sq) (z : Kind) (o : Tag) (v : Option Sq) : Pay :=
  let cost := v.map fun i => if i.2=1 then min 6 (d.reach i x) else d.reach i x
  ⟨o,x,z,moves x z o,v,cost.getD 0,v.isNone && opening x z o⟩

theorem payment_eq (row : Raw) (x : Sq) (z : Kind) (o : Tag) (v : Option Sq) :
    payment (rates row) x z o v=offer row x z o v := by
  rw [rates,bfs_eq]
  rfl

scoped instance dAuthentic (x : Sq) (z : Kind) (o : Tag) :
    Decidable (authentic x z o) := by
  cases o <;> unfold authentic <;> infer_instance

scoped instance dRoute (r : Raw) (x : Sq) (z : Kind) (o : Tag) (v : Option Sq) :
    Decidable (route r x z o v) := by
  cases v <;> simp only [route,canQuiet,canTake] <;> infer_instance

scoped instance dQuiet (a : Pay) : Decidable a.quiet := by unfold Pay.quiet; infer_instance

def legal (r : Raw) (x : Sq) (z : Kind) (o : Tag) :=
  decide (authentic x z o ∧ ¬Unscreenable z x (input r).king)

def pool (r : Raw) :=
  let d := rates r
  let victims := names r
  (squares.filter (space r)).flatMap fun x =>
    (candidates.filter fun (z,o) => legal r x z o).flatMap fun (z,o) =>
      (victims.filter (fun v => decide (route r x z o v))).map (payment d x z o)

theorem pool_mem (v : Valid (restricted row) a) : a∈pool row := by
  obtain ⟨⟨eq,routeOk⟩,on⟩ := v.admitted
  apply List.mem_flatMap.mpr
  refine ⟨a.x,List.mem_filter.mpr ⟨on,(space_iff _ _).mpr v.location⟩,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(a.kind,a.who),List.mem_filter.mpr ⟨candidates_mem v.legal,
    decide_eq_true (And.intro v.legal v.nocheck)⟩,?_⟩
  apply List.mem_map.mpr
  exact ⟨a.victim,List.mem_filter.mpr ⟨names_mem routeOk,decide_eq_true routeOk⟩,
    (payment_eq _ _ _ _ _).trans eq.symm⟩

#print axioms pool_mem
end Chess.Post.Match.Scan

