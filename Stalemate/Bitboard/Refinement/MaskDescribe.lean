import Stalemate.Constructive.Range
import Stalemate.Bitboard.Refinement.WordWalk
import Stalemate.Bitboard.Traversal.BitNeed

namespace BitSearch.Fast
open BitSearch.Correct
set_option maxHeartbeats 850000

structure RowMask (r : Config) : Prop where
  bound : r.missing.toNat < 65536
  bits : ∀ i, i<64 → (bit r.missing i=true ↔ i<16 ∧ r.tar[i]! = 64)

/-- White location information needed for the incrementally updated bit masks. -/
structure Locations (b : Board) : Prop where
  range : ∀ i, i<16 → b.pos i ≤ 64
  invert : ∀ i, i<16 → b.pos i<64 → b.who (b.pos i)=i
  back : ∀ s, s<64 → bit b.w s=true → b.who s<16 ∧ b.pos (b.who s)=s
  front : ∀ i, i<16 → b.pos i<64 → bit b.w (b.pos i)=true

private theorem bits_fold (l : List Nat) (f : Nat → Bool) (b : Board) (s : Nat)
    (ok : ∀ i ∈ l, f i=true → b.pos i<64) (z : U) :
    bit (l.foldl (fun x i => if f i then x ||| sq (b.pos i) else x) z) s=true ↔
      bit z s=true ∨ ∃ i ∈ l, f i=true ∧ b.pos i=s := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons,ih (fun i hi => ok i (List.mem_cons_of_mem _ hi))]
    by_cases h : f a=true
    · rw [if_pos h,bit_or,bit_sq (ok a (by simp) h)]
      simp only [Bool.or_eq_true,decide_eq_true_eq,List.mem_cons]
      constructor
      · rintro ((za|eq)|⟨i,hi,fi,ei⟩)
        · exact .inl za
        · exact .inr ⟨_,.inl rfl,h,eq⟩
        · exact .inr ⟨_,.inr hi,fi,ei⟩
      · rintro (z'|⟨i,rfl|hi,fi,ei⟩)
        · exact .inl (.inl z')
        · exact .inl (.inr ei)
        · exact .inr ⟨i,hi,fi,ei⟩
    · simp [h]

private def vstep (b : Board) (i : Nat) (x : U) := if b.pos i != 64 then x ||| sq (b.pos i) else x
private def victimsLoop [ForIn Id Mask Nat] (r : Config) (b : Board) : U := Id.run do
  let mut mask : U := 0
  for i in Mask.mk r.missing do
    let s := b.pos i
    if s != 64 then mask := mask ||| sq s
  return mask
private def through [ForIn Id Mask Nat] (r : Config) (b : Board) : U :=
  forIn (m:=Id) (Mask.mk r.missing) 0 (fun i v => .yield (vstep b i v))
private theorem vloop [ForIn Id Mask Nat] (r : Config) (b : Board) :
    victimsLoop r b = through r b := by
  have one (i : Nat) (v : U) :
      (ForInStep.yield (vstep b i v) : Id (ForInStep U)) =
      (if b.pos i != 64 then .yield (v ||| sq (b.pos i)) else .yield v) := by
    unfold vstep; split <;> rfl
  simp only [through,victimsLoop,Id.run,Id.bind_eq,Id.pure_eq,one]
  <;> rfl
private theorem vraw (r : Config) (b : Board) :
    victimsAt r b = walk (vstep b) 64 r.missing 0 := by
  exact vloop r b

theorem victim_iff {r : Config} {b : Board} (hr : RowMask r) (range : ∀ i, i<16 → b.pos i ≤ 64)
    {s : Nat} (hs : s<64) :
    bit (victimsAt r b) s=true ↔ ∃ i, i<16 ∧ r.tar[i]! = 64 ∧ b.pos i=s := by
  let f := fun i => b.pos i != 64
  have index (i : Nat) : i ∈ (List.range 64).filter (bit r.missing) ↔ i<16 ∧ r.tar[i]! = 64 := by
    rw [List.mem_filter,List.mem_range]
    by_cases hi : i<64
    · simp [hi,hr.bits _ hi]
    · simp [hi,show ¬ i<16 by omega]
  rw [vraw,walk_list]
  unfold vstep
  rw [bits_fold _ f b s _ 0,bit_z]
  · simp only [index,Bool.false_eq_true,false_or,f,bne_iff_ne]
    constructor
    · rintro ⟨i,⟨hi,miss⟩,_,pos⟩; exact ⟨i,hi,miss,pos⟩
    · rintro ⟨i,hi,miss,pos⟩; exact ⟨i,⟨hi,miss⟩,by omega,pos⟩
  · intro i hi h
    have := range i ((index i).mp hi).1
    simp [f] at h
    omega

def boundTo (r : Config) (b : Board) (i : Nat) :=
  r.tar[i]! != 64 && r.cost b i (b.pos i) > 0

theorem forced_iff {r : Config} {b : Board}
    (alive : ∀ i, i<16 → r.tar[i]! ≠ 64 → b.pos i<64) (s : Nat) :
    bit (forcedAt r b) s=true ↔ ∃ i, i<16 ∧ boundTo r b i=true ∧ b.pos i=s := by
  have eq : forcedAt r b = (List.range 16).foldl
      (fun x i => if boundTo r b i then x ||| sq (b.pos i) else x) 0 := by
    have one (i : Nat) (x : U) : (if r.tar[i]! != 64 && r.cost b i (b.pos i) > 0 then
        ForInStep.yield (x ||| sq (b.pos i)) else .yield x) =
        ForInStep.yield (if boundTo r b i then x ||| sq (b.pos i) else x) := by
      unfold boundTo; split <;> rfl
    simp only [forcedAt,Id.run,pure_bind,bind_pure,Std.Range.finite_forIn_eq_forIn_range']
    simp only [Id.run,Id.bind_eq,Id.pure_eq,one,List.forIn_yield_eq_foldl,List.range_eq_range']
    <;> rfl
  rw [eq,bits_fold _ (boundTo r b) b s _ 0,bit_z]
  · simp [List.mem_range]
  · intro i hi h
    exact alive i (List.mem_range.mp hi) (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp h).1)

theorem tags {r : Config} {b : Board} (hr : RowMask r) (hb : Locations b) :
    Tagged r b (victimsAt r b) := by
  intro s hs w
  rw [victim_iff hr hb.range hs]
  obtain ⟨id,pos⟩ := hb.back s hs w
  constructor
  · rintro ⟨i,hi,mi,si⟩
    have e := hb.invert i hi (by omega)
    rw [si] at e
    exact e.symm ▸ mi
  · exact fun h => ⟨_,id,h,pos⟩
#print axioms tags
end BitSearch.Fast
