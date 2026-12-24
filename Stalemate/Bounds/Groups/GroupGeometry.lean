import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Groups.GroupCount
import Stalemate.Bounds.Opening.Officers

namespace Chess.Groups
open Kind

variable {k i j a s : Sq} {home block pins : List Sq} {q : Pos}

/-- An interior point on a chess ray has one of four line directions.
    Two distinct interior points on the same ray are ordered. -/
private theorem ray_order (hi : between k a i=true) (hj : between k a j=true)
    (ne : i≠j) : between k j i=true ∨ between k i j=true := by
  have diff : ¬ (i.1=j.1 ∧ i.2=j.2) := fun h => ne (Prod.ext h.1 h.2)
  simp only [between,decide_eq_true_eq,mid] at hi hj ⊢
  rcases hi with t|t|t|t <;> rcases hj with v|v|v|v
  all_goals try (exfalso; arith)
  · by_cases w : mid k.2 j.2 i.2
    · left; left; unfold mid at w; arith
    · right; left; unfold mid at w; arith
  · by_cases w : mid k.1 j.1 i.1
    · left; right; left; unfold mid at w; arith
    · right; right; left; unfold mid at w; arith
  · by_cases w : mid k.1 j.1 i.1
    · left; right; right; left; unfold mid at w; arith
    · right; right; right; left; unfold mid at w; arith
  · by_cases w : mid k.1 j.1 i.1
    · left; right; right; right; unfold mid at w; arith
    · right; right; right; right; unfold mid at w; arith

private theorem trimmed (h : a ∈ ray k home i) (mem : j ∈ home) (line : between k a j=true) :
    between k j i ≠ true := by
  have ok := (List.mem_filter.mp h).2
  intro step
  have bad := List.any_eq_true.mpr (⟨j,mem,by simp [line,step]⟩ :
    ∃ w ∈ home, (decide (w=a) || (between k a w && between k w i))=true)
  simp [bad] at ok

theorem ray_disjoint (hi : i ∈ home) (hj : j ∈ home) (ne : i≠j) :
    disjoint (pinGroup k home i) (pinGroup k home j) := by
  intro a ma mb
  change a ∈ ray k home i at ma
  change a ∈ ray k home j at mb
  have bi := (Bool.and_eq_true_iff.mp (List.mem_filter.mp ma).2).1
  have bj := (Bool.and_eq_true_iff.mp (List.mem_filter.mp mb).2).1
  exact (ray_order bi bj ne).elim (trimmed ma hj bj) (trimmed mb hi bi)

theorem groups_apart (nb : block.Nodup) (np : pins.Nodup) (friendly : pins ⊆ home) :
    (fromMasks k home block pins).Pairwise disjoint := by
  apply List.pairwise_append.mpr
  refine ⟨singleton_apart nb,?_,?_⟩
  · apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun hi hj ne => ray_disjoint (friendly hi) (friendly hj) ne) np
  · intro z hz g hg t mt opt
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
    have eq : t=s := List.mem_singleton.mp mt
    subst t
    have no := (List.mem_filter.mp hg).2
    have bad : g.opt.any block.contains=true := List.any_eq_true.mpr ⟨s,opt,List.contains_iff_mem.mpr hs⟩
    simp [bad] at no

theorem mem_bits (a : Sq) : a ∈ bits ↔ a ∈ squares := by
  rw [mem_squares]; cases a
  simp only [bits,List.mem_flatMap,List.mem_map,files,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨v,hv,u,hu,rfl,rfl⟩; exact ⟨hu,hv⟩
  · exact fun h => ⟨_,h.2,_,h.1,rfl,rfl⟩

private theorem reverse_line (h : between a k i=true) : between k a i=true := by
  simp only [between,mid,decide_eq_true_eq] at h ⊢
  rcases h with z|z|z|z
  · left; arith
  · right; left; arith
  · right; right; left; arith
  · right; right; right; arith

private theorem same_axis (h : between a k i=true) : orth a k=orth k i := by
  apply Bool.eq_iff_iff.mpr
  simp only [orth,between,mid,decide_eq_true_eq] at h ⊢
  rcases h with z|z|z|z <;> arith

private theorem bishop_axis (h : between a k i=true) (d : diag a k=true) : orth k i=false := by
  simp only [diag,orth,between,mid,decide_eq_true_eq,decide_eq_false_iff_not] at h d ⊢
  rcases h with z|z|z|z <;> arith

def HomeAt (q : Pos) (home : List Sq) :=
  ∀ s ∈ home, s ∈ squares ∧ ∃ z, q.board s=some (white,z)
def BlocksAt (q : Pos) (block : List Sq) :=
  ∀ s ∈ block, ∃ z, q.board s=some (black,z)
def PinsAt (q : Pos) (pins : List Sq) :=
  ∀ s ∈ pins, ∃ a, AbsolutePin q s a
def Finished (q : Pos) (gs : List Group) :=
  ∀ g ∈ gs, ∃ t ∈ g.opt, fixed q g.kind t=true

theorem pin_in_group (turn : q.turn=white) (friends : HomeAt q home)
    (pin : AbsolutePin q i a) :
    a ∈ ray (q.royal white) home i ∧
    fixed q (pinGroup (q.royal white) home i).kind a=true := by
  obtain ⟨ha,⟨c,z,occ,enemy,slide,hit⟩,step,path⟩ := pin
  rw [turn] at step enemy hit path
  have dark : c=black := by cases c <;> first | rfl | exact (enemy rfl).elim
  subst c
  constructor
  · apply List.mem_filter.mpr
    refine ⟨(mem_bits _).mpr ha,Bool.and_eq_true_iff.mpr ⟨reverse_line step,?_⟩⟩
    simp only [Bool.not_eq_true',List.any_eq_false]
    intro s hs bad
    obtain ⟨valid,w,piece⟩ := friends _ hs
    rcases Bool.or_eq_true_iff.mp bad with eq|early
    · have equal := of_decide_eq_true eq
      subst s; rw [occ] at piece; simp [white,black] at piece
    · obtain ⟨line,bef⟩ := Bool.and_eq_true_iff.mp early
      have ne : s≠i := by
        intro eq; subst s; simp [between,mid] at bef
      rw [path s valid (reverse_line line) ne] at piece
      contradiction
  · rcases slide with rfl|rfl|rfl
    · have axis := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).2).1
      have w := (same_axis step).symm.trans axis
      simp [pinGroup,fixed,occ,w]
    · have d := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).2).1
      simp [pinGroup,fixed,occ,bishop_axis step d]
    · simp [pinGroup,fixed,occ]

theorem finished (turn : q.turn=white) (friends : HomeAt q home) (bs : BlocksAt q block)
    (pinsOk : PinsAt q pins) : Finished q (fromMasks (q.royal white) home block pins) := by
  intro g hg
  rcases List.mem_append.mp hg with hb|hp
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
    obtain ⟨z,atS⟩ := bs _ hs
    exact ⟨s,List.mem_singleton_self _,by simp [single,fixed,atS]⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
    obtain ⟨a,h⟩ := pinsOk _ hi
    exact ⟨a,pin_in_group turn friends h⟩

#print axioms groups_apart
#print axioms finished
end Chess.Groups
