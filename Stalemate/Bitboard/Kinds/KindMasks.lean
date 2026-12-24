import Stalemate.Bitboard.Kinds.KindPaint
namespace BitSearch.Fast.Site
open Layers
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
variable {b : Board} {c k s : Nat} {m : Move}
variable (h : Safe b m c) (v : Rich b c)
include h v
theorem Safe.ordinaryPromotion (pd : m.pr<6) : ¬m.castle<32 := by
  intro fort
  have pawn := (h.promo pd).1
  rw [(h.fort fort).2.1,v.kingKind h.side] at pawn
  contradiction

theorem Safe.arrivalClear (k : Nat) :
    takeInk b m k m.dst (tag b k (b.who m.dst))=false := by
  have clear : bitAt (hit b m) (tag b k) m.dst=false := by
    rw [bitAt,h.free];rfl
  unfold hit at clear
  unfold takeInk
  split
  · next cap =>
    rw [if_pos cap,remove_bit v.ok cap (h.taken cap).1 (tag b k) rfl _] at clear
    simpa only [bitAt,flip,press,line,tag,decide_eq_true_eq,cap,true_and] using clear
  · next notCap => rw [if_neg notCap] at clear;exact clear

theorem Safe.promLayer (k : Nat) (hk : k<6) (pay : Nat) (pd : m.pr<6) :
    bit (view (b.make m pay) k) m.dst=tag (b.make m pay) k ((b.make m pay).who m.dst) := by
  have apart := (h.hitValid v.ok).vacant h.mover h.dest h.free
  rw [h.hitPos] at apart
  have arrive : (b.make m pay).who m.dst=m.id := by
    rw [h.who pay h.dest,last,if_neg (h.ordinaryPromotion v pd)]
    simp [next,Line.shift,Line.put]
  rw [trace_layer h v hk,v.layer _ hk _ h.dest,h.arrivalClear v,arrive]
  simp [moveInk,fortInk,h.ordinaryPromotion v pd,pd,press,bit_sq h.src,apart,
    bit_sq h.dest,tag,h.mover,h.kind pay h.mover]

theorem Safe.staticLayer (k : Nat) (hk : k<6) (hs : s<64) (pay : Nat)
    (no : ¬(m.pr<6 ∧ m.dst=s)) :
    bit (view (b.make m pay) k) s=tag (b.make m pay) k ((b.make m pay).who s) := by
  have same : tag (b.make m pay) k ((b.make m pay).who s)=tag b k ((b.make m pay).who s) := by
    unfold tag
    by_cases on : (b.make m pay).who s<32
    · rw [h.kind pay on]
      split
      · next changed =>
        have old := (h.valid v.ok pay).there _ hs on
        change (b.make m pay).pos ((b.make m pay).who s)=s at old
        have ne : m.castle≠m.id := by have a := h.ordinaryPromotion v changed.1;have d := h.mover;omega
        rw [←changed.2,h.posEdit pay h.mover,if_neg ne,if_pos rfl] at old
        exact False.elim (no ⟨changed.1,old⟩)
      · rfl
    · simp [on]
  rw [same,h.who pay hs,h.updated v.ok (tag b k) rfl,trace_layer h v hk,v.layer _ hk _ hs]
  have cap : takeInk b m k s (tag b k (b.who s)) =
      if m.cap<32 then flip (tag b k (b.who s)) (tag b k) m.cap (sq (b.pos m.cap)) s
      else tag b k (b.who s) := by
    unfold takeInk;split
    · next a => simp [flip,tag,a,press]
    · rfl
  have motion (y : Bool) : moveInk b m k s y =
      fortInk b m k s (flip y (tag b k) m.id (sq (b.pos m.id) ||| sq m.dst) s) := by
    unfold moveInk;dsimp only
    split
    · next pd =>
      have d : m.dst≠s := fun bad => no ⟨pd,bad⟩
      simp [press,bit_or,bit_sq h.dest,d,flip,tag,h.mover]
    · simp [press,flip,tag,h.mover]
  rw [motion,cap]
  unfold shifted fortInk
  dsimp only
  split
  · next fort =>
    obtain ⟨j,hj,eq⟩ := (h.fort fort).2.2.1
    have rook : b.kind m.castle=0 := by rw [eq,v.rook _ _ h.side hj]
    simp [press,flip,tag,fort,rook]
  · rfl

omit h in
theorem Rich.update {g : Geo} (side : c=0 ∨ c=1) (geo : grid g=true)
    (issue : Issued g b c m) (pay : Nat) : Rich (b.make m pay) (1-c) := by
  have hs := v.safe side geo issue
  refine ⟨v.toWhole.update side geo issue pay,?_,?_,?_⟩
  · intro i hi;rw [hs.kind pay hi];split
    · exact (by omega)
    · exact v.smallKind _ hi
  · intro d j hd hj
    rw [hs.kind pay (castle_bounds hd hj).2.2.2.1,v.rook _ _ hd hj]
    split
    · next p =>
      have pawn := (hs.promo p.1).1
      rw [p.2,v.rook _ _ hd hj] at pawn
      contradiction
    · rfl
  · intro k hk s bound
    by_cases promo : m.pr<6 ∧ m.dst=s
    · rw [←promo.2];exact hs.promLayer v k hk pay promo.1
    · exact hs.staticLayer v k hk bound pay promo
#print axioms Rich.update
end BitSearch.Fast.Site
