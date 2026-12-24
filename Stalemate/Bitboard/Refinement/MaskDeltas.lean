import Stalemate.Bitboard.Refinement.MaskDescribe
import Stalemate.Bitboard.Engine.SearchInterface

namespace BitSearch.Fast
open BitSearch.Correct
set_option maxHeartbeats 750000
variable {r : Config} {b u : Board} {i t p : Nat}

structure Proper (r : Config) (b : Board) : Prop extends Locations b where
  alive : ∀ j, j<16 → r.tar[j]! ≠ 64 → b.pos j<64

structure Viable (r : Config) (b : Board) : Prop where
  range : ∀ i, i<16 → b.pos i ≤ 64
  alive : ∀ j, j<16 → r.tar[j]! ≠ 64 → b.pos j<64

def SameExcept (b u : Board) (i : Nat) :=
  ∀ j, j<16 → j ≠ i → b.pos j = u.pos j ∧ b.kind j = u.kind j

structure Slide (b u : Board) (i t p : Nat) : Prop where
  id : i<16
  src : b.pos i<64
  dst : u.pos i=t
  onboard : t<64
  free : bit b.w t=false
  kind : p=6 → u.kind i=b.kind i
  others : SameExcept b u i

theorem Stable_victim (hr : RowMask r) (hb : Proper r b) (hu : Viable r u)
    (h : SameExcept b u i) (e : i<16 → r.tar[i]! = 64 → b.pos i=u.pos i) :
    victimsAt r u = victimsAt r b := by
  apply word_ext
  intro s hs
  have ep : ∀ j, j<16 → r.tar[j]! = 64 → b.pos j=u.pos j := by
    intro j hj mj
    by_cases ne : j=i
    · subst j;exact e hj mj
    · exact (h j hj ne).1
  apply Bool.eq_iff_iff.mpr
  rw [victim_iff hr hu.range hs,victim_iff hr hb.range hs]
  exact ⟨fun ⟨j,hj,mj,pos⟩ => ⟨j,hj,mj,(ep j hj mj).trans pos⟩,
    fun ⟨j,hj,mj,pos⟩ => ⟨j,hj,mj,(ep j hj mj).symm.trans pos⟩⟩

theorem touched_victim (hr : RowMask r) (hb : Proper r b) (hu : Viable r u)
    (h : SameExcept b u i) (missing : r.tar[i]! = 64) (hi : i<16) (s : Nat) (hs : s<64) :
    (bit (victimsAt r u) s=true ↔ u.pos i = s ∨ (bit (victimsAt r b) s=true ∧ b.pos i ≠ s)) := by
  rw [victim_iff hr hu.range hs,victim_iff hr hb.range hs]
  constructor
  · rintro ⟨j,hj,mj,sj⟩
    by_cases e : j=i
    · subst j;exact .inl sj
    have pos := (h j hj e).1.trans sj
    refine .inr ⟨⟨j,hj,mj,pos⟩,?_⟩
    intro eq
    have v := hb.invert i hi (by omega)
    have w := hb.invert j hj (by omega)
    rw [pos] at w
    rw [eq] at v
    exact e (w.symm.trans v)
  · rintro (pos|⟨⟨j,hj,mj,sj⟩,ne⟩)
    · exact ⟨i,hi,missing,pos⟩
    · exact ⟨j,hj,mj,(h j hj (by rintro rfl; contradiction)).1.symm.trans sj⟩

theorem del_victim (hr : RowMask r) (hb : Proper r b) (hu : Viable r u)
    (h : SameExcept b u i) (missing : r.tar[i]! = 64) (hi : i<16)
    (src : b.pos i<64) (dead : u.pos i=64) :
    victimsAt r u = victimsAt r b &&& (~~~sq (b.pos i)) := by
  apply word_ext
  intro s hs
  apply Bool.eq_iff_iff.mpr
  rw [touched_victim hr hb hu h missing hi s hs,bit_and,bit_not _ hs,bit_sq src]
  simp [dead,show 64 ≠ s by omega]

theorem slide_victim (hr : RowMask r) (hb : Proper r b) (hu : Viable r u)
    (h : Slide b u i t p) (missing : r.tar[i]! = 64) :
    victimsAt r u = victimsAt r b ^^^ (sq (b.pos i) ||| sq t) := by
  apply word_ext
  intro s hs
  apply Bool.eq_iff_iff.mpr
  rw [touched_victim hr hb hu h.others missing h.id s hs,h.dst,bit_xor,bit_or,bit_sq h.src,bit_sq h.onboard]
  by_cases e : t=s
  · subst s
    have nv : bit (victimsAt r b) t ≠ true := by
      intro hv
      rw [victim_iff hr hb.range h.onboard] at hv
      obtain ⟨j,hj,_,pos⟩ := hv
      have w := hb.front j hj (by rw [pos]; exact h.onboard)
      rw [pos,h.free] at w;contradiction
    simp [nv]
  by_cases pos : b.pos i=s
  · have yes : bit (victimsAt r b) s=true :=
      (victim_iff hr hb.range hs).mpr ⟨i,h.id,missing,pos⟩
    simp [e,pos,yes]
  · simp [e,pos]

def Unchanged (r : Config) (b u : Board) :=
  ∀ j, j<16 → r.tar[j]! ≠ 64 → b.pos j=u.pos j ∧ b.kind j=u.kind j

theorem held_forced (hb : Proper r b) (hu : Viable r u) (h : Unchanged r b u) :
    forcedAt r u=forcedAt r b := by
  apply word_ext
  intro s _
  apply Bool.eq_iff_iff.mpr
  rw [forced_iff hu.alive,forced_iff hb.alive]
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  by_cases m : r.tar[j]! = 64
  · simp [boundTo,m]
  · obtain ⟨pos,k⟩ := h j hj m
    simp only [boundTo,Config.cost,pos,k]

theorem held_need (h : Unchanged r b u) (p : Bool)
    (ok : broken r b p = broken r u p) : need r u p = need r b p := by
  have eq : (List.range 16).map (bill r b p) = (List.range 16).map (bill r u p) := by
    apply List.map_congr_left
    intro j hj
    by_cases m : r.tar[j]! = 64
    · simp [bill,m]
    · obtain ⟨pos,k⟩ := h j (List.mem_range.mp hj) m
      simp only [bill,Config.cost,pos,k]
  rw [need_sum,need_sum,eq,ok]

theorem slide_forced (hb : Proper r b) (hu : Viable r u) (h : Slide b u i t p)
    (tag : r.tar[i]! ≠ 64) :
    forcedAt r u = (forcedAt r b &&& (~~~sq (b.pos i))) |||
      (if (if p==6 then r.cost b i t else r.cost u i t)==0 then 0 else sq t) := by
  have fin : (if p==6 then r.cost b i t else r.cost u i t) = r.cost u i t := by
    by_cases e : p=6
    · simp [e,Config.cost,h.kind e]
    · simp [e]
  rw [fin]
  apply word_ext
  intro s hs
  apply Bool.eq_iff_iff.mpr
  have dest : bit (if r.cost u i t==0 then 0 else sq t) s = true ↔ boundTo r u i=true ∧ u.pos i=s := by
    by_cases z : r.cost u i t = 0
    · simp [z,bit_z,h.dst,boundTo]
    · simp [z,bit_sq h.onboard,h.dst,boundTo,tag,show r.cost u i t > 0 by omega]
  rw [bit_or,Bool.or_eq_true,dest,bit_and,Bool.and_eq_true,bit_not _ hs,bit_sq h.src,
      forced_iff hu.alive,forced_iff hb.alive]
  have same (j : Nat) (hj : j<16) (ne : j ≠ i) : boundTo r b j = boundTo r u j := by
    obtain ⟨pos,k⟩ := h.others j hj ne
    simp only [boundTo,Config.cost,pos,k]
  constructor
  · rintro ⟨j,hj,mj,sj⟩
    by_cases e : j=i
    · subst j;exact .inr ⟨mj,sj⟩
    have pos := (h.others j hj e).1.trans sj
    refine .inl ⟨⟨j,hj,(same j hj e).trans mj,pos⟩,?_⟩
    simp only [Bool.not_eq_true',decide_eq_false_iff_not]
    intro eq
    have v := hb.invert i h.id h.src
    have w := hb.invert j hj (by omega)
    rw [pos] at w
    rw [eq] at v
    exact e (w.symm.trans v)
  · rintro (⟨⟨j,hj,mj,sj⟩,ne⟩|⟨a,ps⟩)
    · have e : j ≠ i := by rintro rfl; simp [sj] at ne
      exact ⟨j,hj,(same j hj e).symm.trans mj,(h.others j hj e).1.symm.trans sj⟩
    · exact ⟨i,h.id,a,ps⟩
#print axioms slide_forced
#print axioms slide_victim
end BitSearch.Fast
