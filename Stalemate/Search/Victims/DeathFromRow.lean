import Stalemate.Search.Victims.DeathViewScan

/-! The mathematical model can be evaluated from the target record alone.
    Erasing the hidden move history, all Black pieces and every paid
    count leaves exactly the same mask sweep and victim charges. -/
namespace Chess.Cpp.Victim
open Ledger Deaths Survivor Reconstruct Generator.Cpp Kind
noncomputable section
attribute [local irreducible] levels prices trySet

variable {tg : Targets} {p q : Pos} {l out : Labels} {s a : Sq}
    {cs : Option Bool} {x row : Raw} {spare : Int}

theorem Same.probe_eq (v : Same p l q out) (good : Valid 5 q.board out) :
    trial cs p l=trial cs q out := by
  funext e left
  unfold trial probe
  rw [v.targets,v.signature]
  dsimp only
  split
  · rw [←v.initial]
    exact (v.initAgree good _ _ _ _).trySet_eq _ _
  · rfl

theorem Same.result_eq (v : Same p l q out) (good : Valid 5 q.board out) :
    result cs p l spare=result cs q out spare := by
  simp only [result,v.guards,v.targets,v.probe_eq good]

theorem Same.surface_eq (v : Same p l q out) (good : Valid 5 q.board out) :
    surface cs p l spare=surface cs q out spare := by
  unfold surface
  rw [v.result_eq good,v.targets]

def rowCosts (x : Raw) :=
  result (modeOf x) (position (rowTargets x)) (identities (rowTargets x)) (getF x 17)

def rowSurface (x : Raw) :=
  surface (modeOf x) (position (rowTargets x)) (identities (rowTargets x)) (getF x 17)

theorem spare_same (mem : x ∈ Cpp.alternatives row) :
    getF x 17=getF row 17 := by
  unfold Cpp.alternatives at mem
  split at mem
  · simp at mem
    rw [mem]
  · next i e =>
    have m := List.mem_of_find?_eq_some e
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    have low := List.mem_range.mp hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · rfl
    · unfold getF
      have ne : u+8 ≠ 17 := by omega
      simp [Array.set!,Array.setIfInBounds,ne]
      split <;> simp [ne,Ne.symm ne]

theorem row_costs (mem : x ∈ Cpp.alternatives row)
    (ag : Agrees (rowTargets x) q l) (v : Valid 5 q.board l) (mode : modeOf x=cs) :
    rowCosts x = result cs q l (getF row 17) := by
  unfold rowCosts
  rw [spare_same mem,mode,(canonical ag v).result_eq v]

theorem row_surface (mem : x ∈ Cpp.alternatives row)
    (ag : Agrees (rowTargets x) q l) (v : Valid 5 q.board l) (mode : modeOf x=cs) :
    rowSurface x = surface cs q l (getF row 17) := by
  unfold rowSurface
  rw [spare_same mem,mode,(canonical ag v).surface_eq v]

#print axioms row_surface
end
end Chess.Cpp.Victim
