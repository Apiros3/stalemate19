import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Moves.ProbeWalk
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x y : Frame} {n : Node} {v : Victim} {ex sp : Nat}
  {k : Kind} {cfg : Config} {t : Chess.Move} {m : BitSearch.Move}

variable {q s i : Sq}

theorem epTarget (h : Aligned r x n v) (hq : q ∈ squares) :
    x.b.ep=index q ↔ n.p.ep=some q := by
  rw [h.layout.ep]
  have ep := h.book.ep
  cases e : n.p.ep with
  | none => simp [Nat.ne_of_gt (square_lt hq)]
  | some a =>
    rw [e] at ep
    have ha : a ∈ squares := ep.1
    simp [index_eq ha hq]

def canFrom (n : Node) (sp : Nat) (q s : Sq) :=
  let z := asKind n.p s
  decide (Chess.Cpp.distance z s q ≤ sp) ||
    (decide (z=.pawn) && (decide (7 ≤ sp+s.2) ||
        decide (s=(q.1,q.2+1) ∧ n.p.ep=some q) ||
        decide (0<sp ∧ s.2=1 ∧ q=(s.1,s.2+1)))) ||
    n.pending.any fun sh => decide ((n.l s).origin = corner white sh)

theorem pending_eq (h : Aligned r x n v) (head : Header cfg r) (hi : i∈origins) :
    (x.pending && index i==(if cfg.cm==1 then 7 else 0)) =
      (n.pending.any fun sh => decide (i=corner white sh)) := by
  rw [h.pend]
  cases e : n.pending with
  | none => rfl
  | some sh =>
    rw [aligned_mode h head _ e]
    have mem := origin_mem hi
    cases sh
    · apply Bool.eq_iff_iff.mpr
      exact (beq_iff_eq.trans (index_eq mem (t:=(0,0)) (by decide))).trans decide_eq_true_iff.symm
    · apply Bool.eq_iff_iff.mpr
      exact (beq_iff_eq.trans (index_eq mem (t:=(7,0)) (by decide))).trans decide_eq_true_iff.symm

theorem can_one (h : Aligned r x n v) (head : Header cfg r) (grid : Load.boardPrices cfg.g=true)
    (hi : i∈origins) (seen : findWhite n.p n.l i=some (s,k)) (sp : Nat) (hq : q∈squares) :
    works cfg x.b (index q) sp x.pending (index i) = canFrom n sp q s := by
  obtain ⟨hs,occ,org⟩ := findWhite_info seen
  obtain ⟨pos,kind⟩ := h.layout.alive h.book.valid hi seen
  have first := (mem_squares _).mp hs
  have second := (mem_squares _).mp hq
  have rank : BitSearch.rank (index s)=s.2 := by unfold BitSearch.rank index; arith
  have down : index q+8=index s ↔ s=(q.1,q.2+1) := by
    rw [Prod.ext_iff]; unfold index; dsimp; arith
  have up : index q=index s+8 ↔ q=(s.1,s.2+1) := by
    rw [Prod.ext_iff]; unfold index; dsimp; arith
  have ne := Nat.ne_of_lt (square_lt hs)
  have kindAt : asKind n.p s=k := by simp [asKind,occ]
  dsimp only [works,testSq,canFrom]
  rw [pending_eq h head hi,pos,kind,(Load.grid _ grid k hs hq).1,kindAt,rank,org]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq,
    pawn_eq,down,up,epTarget h hq,ne,ne_eq,show index s = 64 ↔ False from iff_false_intro ne,
    not_false_eq_true,true_and,and_assoc]
  rw [show sp ≥ 7-s.2 ↔ 7 ≤ sp+s.2 by arith,show ¬sp=0 ↔ 0<sp by arith]

theorem lost_iff : s∈missingLive r.tg n.p n.l ↔
    s∈squares ∧ (∃ z, n.p.board s=some (white,z)) ∧ r.tg (n.l s).origin=none := by
  simp [missingLive,Chess.Cpp.live,Chess.Groups.mem_bits,mine_iff,Chess.Endpoint.Friendly,and_assoc]
  exact fun _ => and_comm

theorem absent_iff (rates : Rates cfg r.tg) (hi : i∈origins) :
    cfg.tar[index i]! = 64 ↔ r.tg i=none := by
  cases e : r.tg i with
  | none => exact iff_of_true (rates.missing _ hi e) rfl
  | some a =>
    obtain ⟨hs,tar,_⟩ := rates.targets _ hi _ e
    simp [tar,Nat.ne_of_lt (square_lt hs)]

theorem sixtyFour {j : Nat} (hj : j<16) : ∃ i ∈ origins, index i=j := by
  have mem := List.mem_range.mpr hj
  rw [slots] at mem
  exact List.mem_map.mp mem

end BitSearch.Correct.Physical
