import Stalemate.Generation.Filters.PostInput
/-! Matching tables for the archived row. Requests occur in the order
    blocks, pins, then escapes. Each class uses the least set bit first. -/
namespace Chess.Post.Match
open Ledger Kind Cpp Cpp.Survivor Endpoint Generator.Cpp Reconstruct
noncomputable section
variable {q : Pos} {l : Labels} {row : Raw} {n : Nat} {cs : Option Bool}
  {st : GState} {sub : List Sq} {i : Cover.Input}

def jobs (i : Cover.Input) : List Request :=
  ((Branch.bitOrder.filter (fun t => decide (i.caps t))).map Request.block ++
    (Branch.bitOrder.filter (fun t => decide (i.pins t))).map Request.pin) ++
    (Branch.bitOrder.filter (fun t => decide (i.escape t))).map Request.escape

theorem jobs_once (i : Cover.Input) : (jobs i).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨?_,?_,?_⟩,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.Pairwise.filter _ Cover.bitOnce)
    intro _ _ ne e; exact ne (Request.block.inj e)
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.Pairwise.filter _ Cover.bitOnce)
    intro _ _ ne e; exact ne (Request.pin.inj e)
  · intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    simp
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.Pairwise.filter _ Cover.bitOnce)
    intro _ _ ne e; exact ne (Request.escape.inj e)
  · intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with h|h <;>
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;> simp

def table (row : Raw) (admitPay : Pay → Prop) : Table :=
  ⟨input row,forbidden (input row) (pawnBoard row),jobs (input row),
    admitPay,(getF row 20).toNat,fun _ => inferInstance⟩

theorem job_layout (v : Cover.Valid (input row) q) (allowance : Pay → Prop) (j : Request) :
    j ∈ (table row allowance).jobs ↔ (table row allowance).needed j := by
  cases j with
  | block t =>
    simp [table,jobs,Table.needed,Cover.bitEq]
    exact fun h => (v.caps t h).1
  | pin t =>
    simp [table,jobs,Table.needed,Cover.bitEq]
    exact fun h => (v.pins t h).1
  | escape t =>
    simp [table,jobs,Table.needed,Cover.bitEq]
    exact fun h => h.1

theorem geometry (pr : Printed n st sub cs q l row) (h : ThroughPlans q l cs st sub)
    (allowance : Pay → Prop) : Geometry (table row allowance) q := by
  have v : Cover.Valid (input row) q := by rw [input_eq pr h]; exact Cover.atCall h
  refine ⟨v,job_layout v allowance,jobs_once _,?_⟩
  intro t live
  change ¬forbidden (input row) (pawnBoard row) t
  rw [forbidden_eq pr h.actual.ok.valid]
  exact safe v live

theorem drops_eq (n : Nat) (cs : Option Bool) (q : Pos) (l : Labels) (st : GState)
    (sub : List Sq) :
    (getF (recordRow n q l cs st sub) 20).toNat=st.d := by
  rw [recordRow,emit,show 20=16+4 from rfl,tail_at]
  change ((st.d:Int).toNat)=st.d
  simp

#print axioms geometry
end
end Chess.Post.Match
