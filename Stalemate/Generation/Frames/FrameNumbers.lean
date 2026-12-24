import Stalemate.Generation.Frames.FrameRun
import Stalemate.Bitboard.Identity.IdentityCount
namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open scoped Chess.Generator.Scan.Run Chess.Generator.Scan.Seed
open BitSearch.Fast
set_option maxHeartbeats 1300000
set_option maxRecDepth 30000

variable {u v : BitSearch.U} {p q : Chess.Generator.Cpp.Mask}

theorem enumeration : Groups.bits.map index = List.range 64 := by decide +kernel

theorem add_count (p : Chess.Generator.Cpp.Mask) [DecidablePred p] (l : List Sq) :
    ((l.filter (fun s => decide (p s))).length:Int) =
      (l.map (fun s => if p s then (1:Int) else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a <;> simp [List.filter_cons,h,ih,Int.add_comm]

theorem Rep.card (rep : Rep u p) [d : DecidablePred p] :
    (BitSearch.pop u:Int)=@countD p d := by
  rw [Load.Wide.pop_all,←enumeration,List.filter_map,List.length_map,
    (bits_perm.filter (bit u ∘ index)).length_eq]
  have eq : squares.filter (bit u ∘ index) = squares.filter (fun s => decide (p s)) := by
    apply List.filter_congr
    intro s hs
    apply Bool.eq_iff_iff.mpr
    exact (rep s hs).trans (iff_of_eq decide_eq_true_eq).symm
  rw [eq,add_count]
  rfl

theorem Rep.inter (h : Rep u p) (k : Rep v q) : Rep (u &&& v) (fun s => p s ∧ q s) := by
  intro s hs
  rw [bit_and,Bool.and_eq_true,h _ hs,k _ hs]

theorem Rep.empty (h : Rep u p) : u=0 ↔ ∀ s∈squares, ¬p s := by
  constructor
  · intro zero s hs a
    have := (h _ hs).mpr a
    rw [zero,bit_z] at this;contradiction
  · intro vacant
    apply word_ext
    intro i hi
    have mem := List.mem_range.mpr hi
    rw [←enumeration] at mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    have hs := (Groups.mem_bits s).mp hs
    rw [bit_z]
    exact Bool.eq_false_iff.mpr (mt (h _ hs).mp (vacant s hs))

theorem baseRow : Rep 255 (fun s => s.2=0) := by unfold Rep; decide +kernel
theorem lower : Rep low (fun s => s.2<6) := by unfold Rep; decide +kernel
theorem taxRep : Rep taxed costly := by
  intro s hs
  rw [taxed,boardMask_eq _ hs,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right hs

variable (b : Seed)

theorem paidPawns : Rep (prepare b).ps.caps b.caps := fun _ hs => caps_eq b hs
theorem oursPawns : Rep (prepare b).ps.own b.own := fun _ hs => own_eq b hs
theorem quietPawns : Rep (prepare b).ps.taken b.p := fun _ hs => taken_eq b hs

theorem cap_sum : (prepare b).cap = capD b.run.s.caps :=
  ((paidPawns b).inter lower).card
theorem tax_sum : (prepare b).tax = taxD b.run.s.caps :=
  ((paidPawns b).inter taxRep).card
theorem own_sum : (prepare b).own = countD b.own := (oursPawns b).card
theorem low_sum : (prepare b).ownLow = countD (fun s => b.own s ∧ s.2<6) :=
  ((oursPawns b).inter lower).card
theorem seat_sum : (encoded b).home = countD (fun s => b.demand s ∧ s.2=0) :=
  ((asks_eq b).inter baseRow).card
theorem bound_sum : size (prepare b) (encoded b) = b.run.size := (need_eq b).card
theorem keep_sum : saved (prepare b) (encoded b) = b.run.save := by
  rw [saved,cap_sum,bound_sum,((need_eq b).inter (paidPawns b)).card]
  rfl
theorem disjoint : (encoded b).frozen &&& (prepare b).ps.taken=0 ↔
    ∀ s∈squares, ¬(b.still s ∧ b.p s) :=
  ((frozen_eq b).inter (quietPawns b)).empty

#print axioms keep_sum
end Chess.Generator.Scan.Rapid
