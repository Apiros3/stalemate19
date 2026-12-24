import Stalemate.Bitboard.Geometry.GeoBetween
/-! The geometry premise is discharged once, with no external execution.
    The two finite tests here use the proved projections of the original
    table builder, avoiding reduction of its full distance computation. -/
namespace BitSearch.Fast.Site
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
namespace Table

private theorem straight :
    ∀ c ∈ [0,1], ∀ j ∈ [0,1],
    let a := homeK c
    let t := homeR c j
    a<64 ∧ t<64 ∧ a≠t ∧ aligned a t=true ∧
    bit (rays a t).snd (endK c j)=true ∧ bit (rays a t).snd (rookTo (endK c j))=true := by
  decide +kernel

private theorem double :
    ∀ c ∈ [0,1], ∀ a ∈ List.range 64, ∀ t ∈ [a+16,a-16],
      t<64 → (a+16=t ∨ t+16=a) → (push a t c=true ∨ hit a t c=true) →
      aligned a t=true ∧ ((a+t)/2) ^^^ 8=t ∧ bit (rays a t).snd ((a+t)/2)=true := by
  decide +kernel

theorem checked : grid geometry=true := by
  apply List.all_eq_true.mpr
  intro c hc
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro j hj
    obtain ⟨ha,ht,ne,al,first,secondBit⟩ := straight c hc j hj
    dsimp only
    rw [between ha ht ne al]
    exact Bool.and_eq_true_iff.mpr ⟨first,secondBit⟩
  · apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro t ht
    split
    · next ok =>
      obtain ⟨⟨limit,step⟩,m⟩ := ok
      have actual := possible (List.mem_range.mp ha) (by simpa using hc : c=0 ∨ c=1) m
      obtain ⟨al,eq,on⟩ := double c hc a ha t ht limit step actual
      rw [between (List.mem_range.mp ha) limit (by omega) al]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true eq,on⟩
    · rfl

end Table

theorem actualRule : GeometryRule geometry Whole := geometryRule Table.checked

theorem actualEquivalent (xs : Array Int) (n : Nat) (cache : Bool) (prior : Nat) :
    run (setup geometry xs) n cache prior=BitSearch.run (setup geometry xs) n cache prior :=
  equivalent Table.checked xs n cache prior

#print axioms Table.checked
#print axioms actualRule
#print axioms actualEquivalent
end BitSearch.Fast.Site
