import Stalemate.Generation.Matching.ScanMatchGo
/-! The scan builds every entry from a payment and the list of tasks
    it serves. Payments to different victims with the same square and
    piece kind necessarily serve the same tasks. -/
namespace Chess.Post.Match.Scan.Fast
open Ledger Kind Cpp Cpp.Survivor Endpoint Generator.Cpp Reconstruct
open scoped Chess.Generator.Scan.Geo Chess.Generator.Scan Chess.Post.Match.Scan
set_option maxHeartbeats 950000
set_option maxRecDepth 19000

def recognizes (r : Raw) (x : Sq) (z : Kind) : Request → Bool
  | .block y => decide (x=y)
  | .pin y => decide ((input r).align y z) && decide ((input r).ray y x)
  | .escape t => decide ((input r).attack x z t)

theorem serves_eq (r : Raw) (a : Pay) (on : space r a.x=true) :
    recognizes r a.x a.kind=hit r a := by
  funext t
  cases t <;> simp [recognizes,hit,ray,on,Bool.and_comm]

def recognized (r : Raw) (ts : List Request) (x : Sq) (z : Kind) (ps : List Pay) : List Entry :=
  if ps.isEmpty then [] else
    let hits := ts.filter (recognizes r x z)
    ps.map fun p => ⟨p,hits⟩

theorem recognized_eq (r : Raw) (x : Sq) (z : Kind) (ps : List Pay)
    (on : space r x=true) (same : ∀ p ∈ ps, p.x=x ∧ p.kind=z) :
    recognized r (tasks r) x z ps=ps.map (entry r) := by
  unfold recognized
  split
  · next nil =>
    cases ps <;> first | rfl | contradiction
  · apply List.map_congr_left
    intro p hp
    obtain ⟨hx,hz⟩ := same _ hp
    rw [←hx,←hz,serves_eq _ _ (by rw [hx];exact on)]
    rfl

theorem splice {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x=g x) : xs.flatMap f=xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.flatMap_cons,h x List.mem_cons_self,
      ih (fun t ht => h t (List.mem_cons_of_mem x ht))]

def payable (r : Raw) (d : Deaths.Table) (victims : List (Option Sq)) (w z b : Nat)
    (x : Sq) (k : Kind) (o : Tag) :=
  (((victims.filter (fun v => decide (route r x k o v))).map (payment d x k o)).filter (small w z b))

theorem uniform (r : Raw) (d : Deaths.Table) (vs : List (Option Sq)) (w z b : Nat)
    (x : Sq) (k : Kind) (o : Tag) :
    ∀ p∈payable r d vs w z b x k o, p.x=x ∧ p.kind=k := by
  intro p hp
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
  exact ⟨rfl,rfl⟩

def entries (r : Raw) (ts : List Request) (w z b : Nat) : List Entry :=
  let d := rates r
  let victims := names r
  (squares.filter (space r)).flatMap fun x =>
    (candidates.filter fun (k,o) => legal r x k o).flatMap fun (k,o) =>
      recognized r ts x k (payable r d victims w z b x k o)

theorem entries_eq (r : Raw) (w z b : Nat) :
    entries r (tasks r) w z b=((pool r).filter (small w z b)).map (entry r) := by
  unfold entries pool
  dsimp only
  rw [List.filter_flatMap,List.map_flatMap]
  apply splice
  intro x hx
  rw [List.filter_flatMap,List.map_flatMap]
  apply splice
  rintro ⟨k,o⟩ _
  exact recognized_eq r x k _ (List.mem_filter.mp hx).2 (uniform _ _ _ _ _ _ _ _ _)

def test (r : Raw) (w z b : Nat) :=
  decide (0<z) &&
  let js := tasks r
  let costly := js.filter (priced r)
  let es := (entries r js w z b).filter (cheap costly js b)
  js.all (fun j => es.any (serves j)) &&
    go (drops r) es costly js.length js [] w z b false

theorem test_eq (r : Raw) (w z b : Nat) : test r w z b=Scan.test r w z b := by
  unfold test Scan.test choices marked
  dsimp only
  rw [entries_eq]

#print axioms test_eq
end Chess.Post.Match.Scan.Fast
