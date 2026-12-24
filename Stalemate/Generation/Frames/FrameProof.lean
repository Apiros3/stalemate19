import Stalemate.Generation.Frames.FrameNumbers
namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open scoped Chess.Generator.Scan.Run Chess.Generator.Scan.Seed
set_option maxHeartbeats 1300000
set_option maxRecDepth 30000

theorem price_sum (b : Seed) : (prepare b).price=b.totalPrice := cachedTotal_eq b

theorem guard_eq (b : Seed) :
    (common (prepare b) && localCuts (prepare b) (encoded b)) = b.cuts := by
  apply Bool.eq_iff_iff.mpr
  simp only [common,localCuts,Seed.cuts,Bool.and_eq_true,decide_eq_true_eq,cap_sum,tax_sum,low_sum,
    seat_sum,bound_sum,keep_sum,disjoint,price_sum]
  constructor
  · rintro ⟨⟨base,coarse,own⟩,home,clear,lost,count,shared⟩
    exact ⟨home,clear,own,base,coarse,lost,count,shared⟩
  · rintro ⟨home,clear,own,base,coarse,lost,count,shared⟩
    exact ⟨⟨base,coarse,own⟩,home,clear,lost,count,shared⟩

theorem final_eq (b : Seed) :
    finalCuts (prepare b) (encoded b)=true ↔ countD b.own ≤ b.run.s.w ∧ b.run.check b.totalPrice=true := by
  simp only [finalCuts,Run.check,decide_eq_true_eq,own_sum,bound_sum,keep_sum,cap_sum,tax_sum,price_sum]
  rfl

theorem process_eq (fn : Callback) (b : Seed) (y : Budget) (z : Officer)
    (hy : y=prepare b) (hz : z=encoded b) (pass : common y=true) :
    process fn b y z hy hz=b.entries.all (fn b) := by
  subst y; subst z
  have guard := guard_eq b
  rw [pass,Bool.true_and] at guard
  have plain : (prepare b).plain=decide (b.slotsToFill=[]) := rfl
  simp only [process,packed_eq,guard,Seed.entries,plain,decide_eq_true_eq,final_eq]
  split
  · split
    · split <;> simp
    · rfl
  · rfl

#print axioms process_eq
end Chess.Generator.Scan.Rapid
