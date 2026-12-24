import Stalemate.Bitboard.Board.LineGeo
namespace BitSearch.Fast.Site
open BitSearch.Correct
set_option maxHeartbeats 950000
set_option maxRecDepth 50000

structure Whole (b : Board) (c : Nat) : Prop extends Marked b where
  len : b.idx.size=144
  live : ∀ d, d=0 ∨ d=1 → b.pos (kingId d)<64
  ep : b.ep<64 → b.who b.ep=32 ∧ bit (b.ours c) (b.ep ^^^ 8)=false ∧ roy (b.who (b.ep ^^^ 8))=false
  flags : ∀ d j, (d=0 ∨ d=1) → (j=0 ∨ j=1) → castleFlag b d j=false →
    b.pos (kingId d)=homeK d ∧ b.pos (rookId d j)=homeR d j

private theorem init_ids :
    ∀ i ∈ List.range 32, init.pos i<64 ∧ init.who (init.pos i)=i ∧ (init.kind i=4 ↔ roy i=true) := by
  rw [literal_eq]
  decide +kernel

private theorem init_squares :
    ∀ s ∈ List.range 64, init.who s≤32 ∧ (init.who s<32 → init.pos (init.who s)=s) ∧
    bit init.w s=light (init.who s) ∧ bit init.b s=dark (init.who s) ∧
    bit init.ki s=roy (init.who s) := by
  rw [literal_eq]
  decide +kernel

theorem initial (c : Nat) : Whole init c := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro i hi; exact Nat.le_of_lt (init_ids i (List.mem_range.mpr hi)).1
  · intro i hi _;exact (init_ids i (List.mem_range.mpr hi)).2.1
  · intro s hs;exact (init_squares s (List.mem_range.mpr hs)).2.1
  · intro s hs;exact (init_squares s (List.mem_range.mpr hs)).1
  · intro i hi;exact (init_ids i (List.mem_range.mpr hi)).2.2
  · intro s hs;exact (init_squares s (List.mem_range.mpr hs)).2.2.1
  · intro s hs;exact (init_squares s (List.mem_range.mpr hs)).2.2.2.1
  · intro s hs;exact (init_squares s (List.mem_range.mpr hs)).2.2.2.2
  · rw [literal_eq];decide +kernel
  · intro d hd;exact (init_ids _ (List.mem_range.mpr (castle_bounds hd (.inl rfl : 0=0 ∨ 0=1)).1)).1
  · intro e; rw [show init.ep=64 by rw [literal_eq];decide +kernel] at e;omega
  · intro d j hd hj _
    rw [literal_eq]
    rcases hd with rfl|rfl <;> rcases hj with rfl|rfl <;> decide +kernel

variable {b : Board} {c d j : Nat} {g : Geo}
theorem Whole.kingKind (h : Whole b c) (hd : d=0 ∨ d=1) : b.kind (kingId d)=4 :=
  (h.king _ (castle_bounds hd (.inl rfl : 0=0 ∨ 0=1)).1).mpr (by rcases hd with rfl|rfl <;> decide)

theorem Whole.fort (h : Whole b c) (hc : c=0 ∨ c=1) (geo : grid g=true)
    (hj : j=0 ∨ j=1) (allowed : castleFlag b c j=false) (safe : castleSafe b g c j=true) :
    kingEnd b c j<64 ∧ b.pos (rookId c j)<64 ∧ rookTo (kingEnd b c j)<64 ∧
    rookTo (kingEnd b c j)≠kingEnd b c j ∧ b.who (kingEnd b c j)=32 ∧
    b.who (rookTo (kingEnd b c j))=32 := by
  obtain ⟨hk,hr⟩ := h.flags _ _ hc hj allowed
  have finish : kingEnd b c j=endK c j := by rw [kingEnd,hk];rfl
  rw [hr,finish]
  obtain ⟨_,_,_,_,rook,dst,to',diff⟩ := castle_bounds hc hj
  have clear : openLine b g c (homeK c) (homeR c j) := by
    rw [castleSafe,hk,hr] at safe
    exact beq_iff_eq.mp ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp safe).1).1)
  obtain ⟨k,r⟩ := castle_grid geo hc hj
  exact ⟨dst,rook,to',diff,h.clear hc clear dst k,h.clear hc clear to' r⟩

theorem Whole.layout (h : Whole b c) (hc : c=0 ∨ c=1) (r : Config)
    (geo : grid r.g=true) (live : ∀ i, i<16 → r.tar[i]! ≠ 64 → b.pos i<64) : Layout r b c := by
  have col (s : Nat) (hs : s<64) : (bit b.w s=true ↔ b.who s<16) := by rw [h.white s hs,light,decide_eq_true_eq]
  refine ⟨h.len,⟨⟨?_,?_,?_,?_⟩,live⟩,h.ok.there,col,?_,?_,?_,h.kingKind hc,h.live _ hc,?_⟩
  · intro i hi;exact h.ok.small _ (by omega)
  · intro i hi;exact h.ok.back _ (by omega)
  · intro s hs on
    have cap := (col s hs).mp on
    exact ⟨cap,h.ok.there _ hs (Nat.lt_trans cap (by decide))⟩
  · intro i hi on
    have w : b.who (b.pos i)=i := h.ok.back _ (by omega) on
    exact (col _ on).mpr (w.symm ▸ hi)
  · intro s hs; rw [h.black s hs,dark,decide_eq_true_eq]
  · intro e;rw [h.white _ e,(h.ep e).1];rfl
  · intro e;exact (h.ep e).2.1
  · intro j hj allowed safe
    obtain ⟨t,r,k,_,off,_⟩ := h.fort hc geo hj allowed safe
    refine ⟨t,?_,r,k⟩
    intro _;rw [h.white _ t,off];rfl

#print axioms initial
#print axioms Whole.layout
end BitSearch.Fast.Site
