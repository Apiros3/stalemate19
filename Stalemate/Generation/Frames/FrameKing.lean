import Stalemate.Generation.Frames.FrameProof
namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open scoped Chess.Generator.Scan.Run Chess.Generator.Scan.Seed
set_option maxHeartbeats 1300000
set_option maxRecDepth 30000

theorem runKing_eq (fn : Callback) (sh : Bool × Nat) (slots : List Int) (cs : Option Bool) (k : Sq) :
    runKing fn sh slots cs k =
      (Endpos.subsets officers).all fun a =>
        let b := Seed.mk sh slots cs k a
        b.entries.all (fn b) := by
  unfold runKing
  dsimp only
  split
  · rename_i pass
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true,List.all_eq_true]
    constructor
    · intro all a ha
      let b := Seed.mk sh slots cs k a
      have hcat : encoded b ∈ catalog cs k := by
        rw [catalog_eq cs k sh slots]
        exact List.mem_map.mpr ⟨a,ha,rfl⟩
      specialize all ⟨encoded b,hcat⟩ (by simp)
      rw [process_eq _ _ _ _ _ _ pass] at all
      exact all
    · intro all z _
      rw [process_eq _ _ _ _ _ _ pass]
      have mem : z.val.act ∈ Endpos.subsets officers := by
        rcases z with ⟨z,e⟩
        change z.act ∈ Endpos.subsets officers
        rw [catalog_eq cs k sh slots] at e
        obtain ⟨a,ha,hz⟩ := List.mem_map.mp e
        rw [←hz]
        exact ha
      exact all _ mem
  · rename_i no
    symm
    apply List.all_eq_true.mpr
    intro a _
    let b := Seed.mk sh slots cs k a
    have fail : b.cuts=false := by
      rw [←guard_eq]
      have bad : common (prepare b)≠true:=no
      simp [bad]
    change b.entries.all (fn b)=true
    simp [Seed.entries,fail]


theorem kingStep_eq (fn : Callback) (odd even : CheckRow)
    (same : ∀ b y,fn b y=original odd even b y)
    (sh : Bool × Nat) (slots : List Int) (cs : Option Bool) (k : Sq) :
    runKing fn sh slots cs k=Joint.kingStep odd even sh slots cs k := by
  have h : fn=original odd even := funext fun b => funext (same b)
  rw [h,runKing_eq,Joint.kingStep_eq,Gate.read,Gate.simple,Gate.simple,←Joint.distribute]
  congr 1
  funext a
  exact Joint.branch_eq odd even ⟨sh,slots,cs,k,a⟩

theorem fastKing_eq (odd even : CheckRow) (sh : Bool × Nat) (slots : List Int)
    (cs : Option Bool) (k : Sq) :
    fastKing odd even sh slots cs k=Joint.kingStep odd even sh slots cs k :=
  kingStep_eq _ odd even (fun _ _ => rfl) sh slots cs k

#print axioms kingStep_eq
end Chess.Generator.Scan.Rapid
