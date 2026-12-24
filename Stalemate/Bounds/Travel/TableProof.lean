import Stalemate.Generation.Masks.Masked
namespace Chess.Routes
open Kind Ledger Reconstruct

def retainedFiles (key : List Int) : List Nat :=
  files.filter fun i => decide (Keys.get key (i,1)=(↑(8+i : Nat) : Int))

theorem retained_mem (key : List Int) : ∀ x ∈ retainedFiles key, x<8 := by
  intro x h; exact List.mem_range.mp (List.mem_filter.mp h).1

theorem retained_key (key : List Int) : wallKey (retainedFiles key) false key=true := by
  apply List.all_eq_true.mpr
  intro x mem; exact (List.mem_filter.mp mem).2

def gridOK (x : FullCard) : Bool :=
  Batch.validGrid (retainedFiles x.key) x.v.bits (feeTable x.f)

theorem masked_rejection {x : FullCard}
    (base : basics x (Keys.Full.demand x.jobs)=true) (grid : gridOK x=true)
    (need : Required x.key x.v.value (Keys.Full.demand x.jobs)) : x.refuted := by
  simp only [basics,Bool.and_eq_true,decide_eq_true_eq] at base
  obtain ⟨⟨fees,first⟩,gap⟩ := base
  have rate : Rate x.key x.v.value (feeTable x.f) :=
    Batch.gridRate (bits:=x.v.bits) (retained_mem x.key) (retained_key x.key) grid
  have no := reject rate fees (start_pass first) need gap
  exact ⟨no,fun _ cap _ init => excluded_scan no init cap⟩

def tablePass (x : FullCard) : Bool :=
  basics x (Keys.Full.demand x.jobs) && gridOK x && fullGoals x

theorem table_reject {x : FullCard} (test : tablePass x=true) : x.refuted := by
  simp only [tablePass,fullGoals,Bool.and_eq_true] at test
  obtain ⟨⟨base,grid⟩,valid,value⟩ := test
  apply masked_rejection base grid
  intro q l g h eq
  rw [←eq] at valid value
  exact Int.le_trans (Keys.Full.demand_bound g h valid) (more value q)

#print axioms table_reject
end Chess.Routes
