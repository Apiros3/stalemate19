import Stalemate.Bitboard.Moves.ProbeSquares
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x y : Frame} {n : Node} {v : Victim} {ex sp : Nat}
  {k : Kind} {cfg : Config} {t : Chess.Move} {m : BitSearch.Move}


theorem retained_layout (path : History cfg r x n) (geo : cfg.g=BitSearch.geometry) :
    Layout cfg x.b x.c := by
  have start : ∃ c w a, (c=0 ∨ c=1) ∧
      Reached ⟨cfg,false,0⟩ (startFrame cfg c w a) x := by
    induction path with
    | start c w a _ _ =>
      exact ⟨if c then 0 else 1,w,a,by cases c <;> simp,.start⟩
    | push _ _ _ issued made _ ih =>
      obtain ⟨c,w,a,side,reach⟩ := ih
      exact ⟨c,w,a,side,.next reach issued made⟩
  obtain ⟨c,w,a,side,reach⟩ := start
  exact preserved (row_preserved Site.actualRule cfg geo) false 0 c w a side x reach

theorem retained_live (path : History cfg r x n) (geo : cfg.g=BitSearch.geometry) :
    ∀ i, i<16 → cfg.tar[i]! ≠64 → x.b.pos i<64 :=
  (retained_layout path geo).white.alive

theorem slot_range (h : Aligned r x n v) (j : Nat) (hj : j<16) : x.b.pos j ≤ 64 := by
  obtain ⟨i,hi,rfl⟩ := sixtyFour hj
  cases e : findWhite n.p n.l i with
  | none => rw [h.layout.gone h.book.valid hi e];exact Nat.le_refl _
  | some z =>
    obtain ⟨s,k⟩ := z
    rw [(h.layout.alive h.book.valid hi e).1]
    exact Nat.le_of_lt (square_lt (findWhite_info e).1)

theorem victim_at (h : Aligned r x n v) (rates : Rates cfg r.tg) (mask : RowMask cfg)
    {q : Sq} (hq : q ∈ squares) :
    bit (Fast.victimsAt cfg x.b) (index q)=true ↔ q∈missingLive r.tg n.p n.l := by
  rw [victim_iff mask (slot_range h) (square_lt hq),lost_iff]
  constructor
  · rintro ⟨j,hj,tag,pos⟩
    obtain ⟨i,hi,rfl⟩ := sixtyFour hj
    cases e : findWhite n.p n.l i with
    | none =>
      rw [h.layout.gone h.book.valid hi e] at pos
      exact False.elim ((Nat.ne_of_gt (square_lt hq)) pos)
    | some z =>
      obtain ⟨s,k⟩ := z
      obtain ⟨hs,occ,org⟩ := findWhite_info e
      rw [(h.layout.alive h.book.valid hi e).1] at pos
      have same := (index_eq hs hq).mp pos
      subst s
      exact ⟨hq,⟨_,occ⟩,org.symm ▸ (absent_iff rates hi).mp tag⟩
  · rintro ⟨_,⟨z,occ⟩,miss⟩
    have hi := in_origins h.book.valid occ
    have seen := (findWhite_iff h.book.valid).mpr ⟨hq,occ,rfl⟩
    exact ⟨_,(code_bounds hi).2.2,(absent_iff rates hi).mpr miss,
      (h.layout.alive h.book.valid hi seen).1⟩

theorem reachable_at (h : Aligned r x n v) (rates : Rates cfg r.tg)
    (head : Header cfg r) (mask : RowMask cfg) (grid : Load.boardPrices cfg.g=true)
    (sp : Nat) {q : Sq} (hq : q ∈ squares) :
    reachable cfg x.b (index q) sp x.pending =
      Chess.Cpp.canReach n (missingLive r.tg n.p n.l) sp q := by
  rw [walkReach]
  change _ = (missingLive r.tg n.p n.l).any (canFrom n sp q)
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨j,hj,w⟩
    obtain ⟨small,on⟩ := List.mem_filter.mp hj
    obtain ⟨lt,tag⟩ := (mask.bits j (List.mem_range.mp small)).mp on
    obtain ⟨i,hi,rfl⟩ := sixtyFour lt
    cases e : findWhite n.p n.l i with
    | none => simp [works,h.layout.gone h.book.valid hi e] at w
    | some z =>
      obtain ⟨s,k⟩ := z
      obtain ⟨hs,occ,org⟩ := findWhite_info e
      rw [can_one h head grid hi e sp hq] at w
      exact ⟨s,lost_iff.mpr ⟨hs,⟨_,occ⟩,org.symm ▸ (absent_iff rates hi).mp tag⟩,w⟩
  · rintro ⟨s,hs,w⟩
    obtain ⟨on,⟨z,occ⟩,miss⟩ := lost_iff.mp hs
    have hi := in_origins h.book.valid occ
    have seen := (findWhite_iff h.book.valid).mpr ⟨on,occ,rfl⟩
    have small := square_lt (origin_mem hi)
    refine ⟨_,List.mem_filter.mpr ⟨List.mem_range.mpr small,
      (mask.bits _ small).mpr ⟨(code_bounds hi).2.2,(absent_iff rates hi).mpr miss⟩⟩,?_⟩
    rw [can_one h head grid hi seen sp hq]
    exact w

theorem required_at (h : Aligned r x n v) (rates : Rates cfg r.tg) (head : Header cfg r)
    (mask : RowMask cfg) (grid : Load.boardPrices cfg.g=true) (sp : Nat) (req : U) {q : Sq}
    (hq : q ∈ squares) :
    bit (Fast.masks cfg x.b sp x.pending req) (index q) =
      (bit req (index q) && !Chess.Cpp.canReach n (missingLive r.tg n.p n.l) sp q) := by
  rw [masks_at _ _ _ _ _ _ (square_lt hq),reachable_at h rates head mask grid sp hq]

#print axioms required_at
#print axioms victim_at
#print axioms retained_live
end BitSearch.Correct.Physical
