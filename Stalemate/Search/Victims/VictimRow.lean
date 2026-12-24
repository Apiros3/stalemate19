import Stalemate.Search.Victims.VictimSweep

/-! An executable copy of the full interpreted row calculation.
    The equivalences are unconditional even outside the valid-play domain. -/
namespace Chess.Cpp.Victim.Exec
open Ledger Deaths Survivor Reconstruct Generator.Cpp
attribute [local irreducible] levels

local instance (p : Kind → Prop) [DecidablePred p] : Decidable (∃ k, p k) :=
  decidable_of_iff (∃ k ∈ Routes.kinds, p k)
    ⟨fun ⟨k,_,h⟩ => ⟨k,h⟩,fun ⟨k,h⟩ => ⟨k,kind_mem k,h⟩⟩

local instance (q : Pos) (l : Labels) (a s : Sq) :
    Decidable (retainedDestination q l a s) := by unfold retainedDestination; infer_instance

def initOK (d : Deaths.Table) (q : Pos) (l : Labels) :=
  squares.all fun s => decide (retainedDestination q l (l s).origin s → d.reach (l s).origin s ≤ 9)

theorem init_eq (d : Deaths.Table) (q : Pos) (l : Labels) :
    initOK d q l=true ↔ InitialGuards d q l := by
  simp only [initOK,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    constructor
    · rintro a s ⟨_,f,_⟩
      exact MemoDFS.square_index_bound (findWhite_info f).1
    · rintro a b s ⟨_,f,_⟩ ⟨_,g',_⟩
      exact (findWhite_info f).2.2.symm.trans (findWhite_info g').2.2
    · rintro a s ⟨z,f,plain⟩
      obtain ⟨hs,_,rfl⟩ := findWhite_info f
      exact h s hs ⟨z,f,plain⟩
  · intro h s _ f
    exact h.short _ _ f

def result (cs : Option Bool) (q : Pos) (l : Labels) (spare : Int) :=
  if spare < 0 ∨ initOK (bfs cs (fun _ _ => false)) q l ≠ true then empty
  else prices cs (actual q l) (play cs q l) spare.toNat

theorem result_eq (cs : Option Bool) (q : Pos) (l : Labels) (spare : Int) :
    result cs q l spare = Victim.result cs q l spare := by
  unfold result Victim.result
  have e : initOK (bfs cs (fun _ _ => false)) q l=true ↔ InitialGuards (cppPaths.empty cs) q l := by
    rw [init_eq,bfs_eq]; rfl
  split
  · next h => rw [if_pos (h.imp_right (fun a => mt e.mpr a))]
  · next h => rw [if_neg (fun h2 => h (h2.imp_right (fun a => mt e.mp a))),prices_eq,play_eq]

def rowCosts (x : Raw) :=
  result (modeOf x) (position (rowTargets x)) (identities (rowTargets x)) (getF x 17)

def rowSurface (x : Raw) :=
  let tg := rowTargets x
  (rowCosts x).surface (stationary (actual (position tg) (identities tg)) (getF x 17))

theorem rowCosts_eq (x : Raw) : rowCosts x=Victim.rowCosts x := by
  rw [rowCosts,Victim.rowCosts,result_eq]

theorem rowSurface_eq (x : Raw) : rowSurface x=Victim.rowSurface x := by
  simp only [rowSurface,Victim.rowSurface,surface,rowCosts_eq,Victim.rowCosts]

#print axioms rowSurface_eq
end Chess.Cpp.Victim.Exec
