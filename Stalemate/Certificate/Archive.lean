import Stalemate.Search.Reference.SearchRows

/-! Archive membership requires an exact match. The hash selects a bucket only.
    Even a constant hash would preserve the result of every lookup. -/
namespace Chess.Generator.Scan.Archive
open Chess.Cpp

abbrev Table := Array (List Raw)

private def slot (size : Nat) (r : Raw) := (hash r).toNat % size

private def insert (t : Table) (r : Raw) : Table :=
  t.modify (slot t.size r) (r :: ·)

def ofList (rows : List Raw) : Table :=
  rows.foldl insert (Array.replicate (rows.length + 1) [])

def contains (t : Table) (r : Raw) : Bool :=
  (t[slot t.size r]?.getD []).any fun x => decide (r = x)

private theorem in_bucket {t : Table} {r : Raw} :
    contains t r = true ↔ r ∈ t[slot t.size r]?.getD [] := by
  rw [contains,List.any_eq_true]
  constructor
  · rintro ⟨x,hx,eq⟩
    exact (of_decide_eq_true eq).symm ▸ hx
  · intro h
    exact ⟨r,h,decide_eq_true rfl⟩

private theorem contains_insert {t : Table} (pos : 0 < t.size) (r x : Raw) :
    contains (insert t x) r = true ↔ r = x ∨ contains t r = true := by
  have bound : slot t.size r < t.size := Nat.mod_lt _ pos
  rw [in_bucket, in_bucket, insert, Array.size_modify, Array.getElem?_modify,
    Array.getElem?_eq_getElem bound]
  by_cases same : slot t.size x = slot t.size r
  · rw [if_pos same]
    exact List.mem_cons
  · rw [if_neg same]
    have ne : r ≠ x := fun eq => same (congrArg (slot t.size) eq.symm)
    exact (or_iff_right ne).symm

private theorem fold_contains (rows : List Raw) (t : Table) (pos : 0 < t.size) (r : Raw) :
    contains (rows.foldl insert t) r = true ↔ r ∈ rows ∨ contains t r = true := by
  induction rows generalizing t with
  | nil => simp
  | cons x xs ih =>
    have more : 0 < (insert t x).size := by rw [insert,Array.size_modify]; exact pos
    rw [List.foldl_cons,ih _ more,contains_insert pos,List.mem_cons]
    exact or_left_comm.trans or_assoc.symm

@[simp] theorem contains_ofList (rows : List Raw) (r : Raw) :
    contains (ofList rows) r = true ↔ r ∈ rows := by
  rw [ofList,fold_contains _ _ (by rw [Array.size_replicate]; exact Nat.succ_pos _),
    in_bucket,Array.getElem?_replicate]
  split <;> simp

#print axioms contains_ofList
end Chess.Generator.Scan.Archive
