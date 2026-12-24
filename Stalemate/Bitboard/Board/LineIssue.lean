import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Board.LineWhole
namespace BitSearch.Fast.Site
set_option maxHeartbeats 700000
variable {b : Board} {g : Geo} {c a t : Nat} {m : Move}

theorem Marked.owner (h : Marked b) (hc : c=0 ∨ c=1)
    (ha : a<64) (own : bit (b.ours c) a=true) :
    b.who a<32 ∧ (b.who a<16 ↔ c=0) ∧ b.pos (b.who a)=a := by
  have facts : b.who a<32 ∧ (b.who a<16 ↔ c=0) := by
    rcases hc with rfl|rfl <;>
      simp [Board.ours,h.white a ha,h.black a ha,light,dark] at own <;> arith
  exact ⟨facts.1,facts.2,h.ok.there _ ha facts.1⟩

theorem Whole.target (h : Whole b c) (ha : a<64)
    (own : bit (b.ours c) a=true) (ht : t<64) (free : bit (b.ours c) t=false)
    (royal : bit b.ki t=false) (cap : regCap b a t<32) :
    b.pos (regCap b a t)<64 ∧ regCap b a t≠b.who a ∧
      roy (regCap b a t)=false ∧ (c=0 → 16≤regCap b a t) := by
  obtain ⟨s,hs,eq,empty,nk⟩ :
      ∃ s, s<64 ∧ regCap b a t=b.who s ∧ bit (b.ours c) s=false ∧ roy (b.who s)=false := by
    unfold regCap
    split
    · next take =>
      have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp take).2
      subst t
      exact ⟨_,Nat.xor_lt_two_pow (n:=6) ht (by decide),rfl,(h.ep ht).2⟩
    · exact ⟨_,ht,rfl,free,(h.ki t ht).symm.trans royal⟩
  rw [eq] at cap ⊢
  have on : b.pos (b.who s)=s := h.ok.there _ hs cap
  refine ⟨by rw [on];exact hs,?_,nk,?_⟩
  · intro bad
    have diff : a≠s := by intro e;subst s;rw [own] at empty;contradiction
    have here : b.pos (b.who a)=a := h.ok.there _ ha (show b.who a<32 by arith)
    rw [←bad,on] at here
    exact diff here.symm
  · intro w
    rw [w] at empty
    simp [Board.ours,h.white s hs,light] at empty
    exact empty

theorem Whole.free (h : Whole b c) (ht : t<64) (p : Nat) (a : Nat) :
    (hit b ⟨b.who a,t,regCap b a t,p,32⟩).who t=32 := by
  simp only [hit]
  split
  · next taken =>
    simp only [Line.remove,line]
    unfold regCap at *
    split at taken
    · next take =>
      have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp take).2
      subst t; simp [(h.ep ht).1]
    · next ordinary =>
      rw [if_neg ordinary,if_pos (show b.pos (b.who t)=t from h.ok.there t ht taken)]
  · next vague =>
    have bound : b.who t≤32 := h.ok.exactEmpty t ht
    change b.who t=32
    unfold regCap at vague
    split at vague
    · next take =>
      have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp take).2
      subst t;exact (h.ep ht).1
    · arith

theorem Whole.safe (h : Whole b c) (hc : c=0 ∨ c=1) (geo : grid g=true)
    (issue : Issued g b c m) : Safe b m c := by
  cases issue with
  | normal a t p ha ht own free royal _ _ promote =>
    obtain ⟨lim,col,on⟩ := h.owner hc ha own
    refine ⟨h.len,hc,lim,col,on.symm ▸ ha,ht,h.target ha own ht free royal,h.free ht p a,?_,?_⟩
    · change p<6 → b.kind (b.who a)=5 ∧ p≠4
      intro low
      split at promote
      · next yes =>
        refine ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp yes).1,?_⟩
        simp at promote
        arith
      · arith
    · intro bad;exact False.elim (Nat.lt_irrefl 32 bad)
  | fortify j hj allowed safe =>
    obtain ⟨lim,col,_,_,_,_,_,_⟩ := castle_bounds hc hj
    obtain ⟨dest,rook,to',diff,off,empty⟩ := h.fort hc geo hj allowed safe
    refine ⟨h.len,hc,lim,col,h.live _ hc,dest,?_,?_,?_,?_⟩
    · intro bad;exact False.elim (Nat.lt_irrefl 32 bad)
    · exact off
    · intro bad;exact False.elim (Nat.lt_irrefl 6 bad)
    · intro _
      exact ⟨rfl,rfl,⟨j,hj,rfl⟩,rook,to',diff,empty⟩

#print axioms Whole.safe
end BitSearch.Fast.Site
