import Stalemate.Generation.Scan.ScanGeometry
import Stalemate.Generation.Filters.PostPipeline
/-! Matching tasks and finite occupancy checks. The formal recognition
table is restricted to squares of the board, as in Solver::generate.
The last theorem in ScanMatch shows that every actual schedule meets
this restriction. -/
namespace Chess.Post.Match.Scan
open Ledger Kind Cpp Cpp.Survivor Endpoint Generator.Cpp Reconstruct
open scoped Chess.Generator.Scan.Geo Chess.Generator.Scan
variable {row : Raw} {a : Pay} {t j : Request} {x : Sq} {ts : List Request}
  {w z b W Z B : Nat}

noncomputable def restricted (row : Raw) :=
  table row fun a => admitted row a ∧ a.x∈squares

def tasks (row : Raw) : List Request :=
  ((Branch.bitOrder.filter (fun t => decide ((input row).caps t))).map Request.block ++
    (Branch.bitOrder.filter (fun t => decide ((input row).pins t))).map Request.pin) ++
    (Branch.bitOrder.filter (fun t => decide ((input row).escape t))).map Request.escape

theorem tasks_eq (row : Raw) : tasks row=(restricted row).jobs := by
  change _=jobs (input row)
  unfold tasks jobs
  congr 3 <;> (try congr 1) <;> funext u <;> congr 1

scoped instance dSeat (r : Raw) : DecidablePred (pawnSeat r) := fun _ => by
  unfold pawnSeat
  infer_instance

scoped instance dPossible (r : Raw) (s : Sq) : Decidable (possible (input r) s) := by
  unfold possible
  rw [←Chess.Generator.Scan.Geo.obs_eq]
  refine decidable_of_iff ((∀ u ∈ squares, between (input r).king s u=true →
    Chess.Generator.Scan.Geo.obs r u=false) ∧ ∃ a ∈ squares, (input r).ray s a) ?_
  · exact and_congr_right (fun _ => ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,h.1.1,h⟩⟩)

def banned (r : Raw) (t : Sq) : Bool :=
  decide (∃ s ∈ squares, pawnSeat r s ∧
    t.2=s.2+1 ∧ one s.1 t.1=true ∧
    (¬possible (input r) s ∨ (diag (input r).king s=true ∧ diag (input r).king t=true)))

theorem banned_iff (row : Raw) (x : Sq) :
    banned row x=true ↔ (restricted row).forbidden x := by
  change _ ↔ forbidden (input row) (pawnBoard row) x
  have eq (s : Sq) : (pawnBoard row).board s=some (white,pawn) ↔ pawnSeat row s := by
    simp [pawnBoard]
  simp only [banned,decide_eq_true_eq,forbidden,eq]

def space (r : Raw) (s : Sq) :=
  decide (¬(input r).friends s ∧ banned r s≠true ∧ ¬Hidden (input r).king (input r).pins s)

theorem space_iff (r : Raw) (x : Sq) :
    space r x=true ↔ (restricted r).available x := by
  simp only [space,decide_eq_true_eq,ne_eq,banned_iff,Table.available]
  rfl

def ray (r : Raw) (s x : Sq) := decide ((input r).ray s x) && space r x

theorem ray_iff (r : Raw) (s x : Sq) : ray r s x=true ↔ (restricted r).ray s x := by
  simp only [ray,Bool.and_eq_true,decide_eq_true_eq,space_iff]
  rfl

def hit (r : Raw) (a : Pay) : Request → Bool
  | .block x => decide (a.x=x)
  | .pin y => ray r y a.x && decide ((input r).align y a.kind)
  | .escape t => decide ((input r).attack a.x a.kind t)

theorem hit_iff (r : Raw) (a : Pay) (t : Request) :
    hit r a t=true ↔ (restricted r).hit a t := by
  cases t <;> simp only [hit,Table.hit,Bool.and_eq_true,decide_eq_true_eq,ray_iff] <;> rfl

def priced (r : Raw) : Request → Bool
  | .block x => decide (x.2<6)
  | .pin y => decide (∀ x ∈ squares, ray r y x=true → ¬(input r).caps x ∧ x.2<6)
  | .escape _ => false

theorem priced_iff (r : Raw) (t : Request) :
    priced r t=true ↔ (restricted r).priced t := by
  cases t with
  | block => simp [priced,Table.priced]
  | escape => simp [priced,Table.priced]
  | pin y =>
    simp only [priced,Table.priced,decide_eq_true_eq,ray_iff]
    exact ⟨fun test x h => test x h.1.1.1 h,fun test x _ h => test x h⟩

def count (r : Raw) (ts : List Request) := (ts.filter (priced r)).length
def remaining (r : Raw) (a : Pay) (ts : List Request) :=
  ts.filter fun t => !(hit r a t)

theorem count_eq (r : Raw) (ts : List Request) :
    count r ts=(restricted r).count ts := by
  unfold count Table.count
  congr 2; funext t
  apply Bool.eq_iff_iff.mpr
  simp only [priced_iff,decide_eq_true_eq]

theorem remaining_eq (r : Raw) (a : Pay) (ts : List Request) :
    remaining r a ts=(restricted r).next a ts := by
  unfold remaining Table.next
  congr 1; funext t
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_true_eq,←hit_iff]
  cases hit r a t <;> decide

#print axioms remaining_eq
#print axioms count_eq
end Chess.Post.Match.Scan

