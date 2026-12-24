import Stalemate.Bounds.Travel.HigherReject
import Stalemate.Bounds.Travel.TableProof
import Stalemate.Generation.Partition

/-!
Each batch is an explicit list of machine-checked exclusions. For any
pair of proposed reconstruction lists, the reduced problem is equivalent
to the original problem, even if the proposed lists have gaps. We keep
the omitted-case obligation from Partition.lean.
-/
namespace Chess.Routes
open Reconstruct

structure Index where
  plies : Nat
  key : List Int
  lines : List Nat

def staticIndex (e : HigherEntry) : Index := ⟨e.plies,e.key,e.lines⟩
def priceIndex (e : FullCard) : Index := ⟨e.plies,e.key,e.lines⟩

def Proved (xs : List Index) : Prop := ∀ e ∈ xs, ¬Realizes e.plies e.key

theorem Proved.append {xs ys : List Index} (a : Proved xs) (b : Proved ys) :
    Proved (xs ++ ys) := by
  intro e mem
  exact (List.mem_append.mp mem).elim (a e) (b e)

theorem indexedStatic {es : List HigherEntry} (checked : ∀ e ∈ es, HigherRefuted e) :
    Proved (es.map staticIndex) := by
  intro e mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  exact (checked _ hx).1

theorem indexedPrice {es : List FullCard} (checked : ∀ e ∈ es, e.refuted) :
    Proved (es.map priceIndex) := by
  intro e mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  exact (checked _ hx).1

def discard (cases : List Index) (limit : Nat) (key : List Int) :=
  cases.any fun e => decide (limit ≤ e.plies ∧ key=e.key)

def pending (cases : List Index) (limit : Nat) (rows : List (List Int)) :=
  rows.filter fun key => !(discard cases limit key)

theorem trim_at {p : Pos} {cases : List Index} (done : Proved cases)
    {limit n : Nat} (cap : n ≤ limit) (init : p=start ∨ p=darkStart)
    (rows : List (List Int)) :
    ruledOut (rows.map fromFields) p n = true ↔
      ruledOut ((pending cases limit rows).map fromFields) p n = true := by
  simp only [pending,ruledOut,List.all_map,List.all_eq_true,Function.comp_apply,
    Bool.not_eq_true',List.mem_filter]
  constructor
  · exact fun h key mem => h key mem.1
  · intro remain key h
    cases d : discard cases limit key with
    | false => exact remain _ ⟨h,d⟩
    | true =>
      obtain ⟨entry,mem,test⟩ := List.any_eq_true.mp d
      obtain ⟨le,eq⟩ := of_decide_eq_true test
      rw [eq]
      exact excluded_scan (done _ mem) init (Nat.le_trans cap le)

theorem reduction {cases : List Index} (done : Proved cases) (odd even : List (List Int)) :
    LeastStalemate 19 ↔
      (InFile odd darkStart 15 ∧ InFile even start 16 ∧
       InFile odd darkStart 17 ∧ InFile even start 18) ∧
      replayed ((pending cases 17 odd).map fromFields)
               ((pending cases 18 even).map fromFields) = true := by
  rw [file_criterion odd even]
  simp only [replayed,Bool.and_eq_true]
  rw [trim_at done (by decide : 15≤17) (.inr rfl) odd,
      trim_at done (by decide : 16≤18) (.inl rfl) even,
      trim_at done (by decide : 17≤17) (.inr rfl) odd,
      trim_at done (by decide : 18≤18) (.inl rfl) even]

#print axioms reduction
end Chess.Routes
