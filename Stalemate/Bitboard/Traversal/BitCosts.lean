import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Traversal.BitLayout

/-! Equality of unit prices. The hypotheses refer only to the static
    precomputed tables and the current identity bytes. -/
namespace BitSearch.Correct
open Chess Chess.Ledger Chess.Cpp Chess.Kind
set_option maxHeartbeats 750000

structure Rates (r : BitSearch.Config) (tg : Targets) : Prop where
  missing : ∀ o ∈ origins, tg o = none → r.tar[index o]! = 64
  targets : ∀ o ∈ origins, ∀ t, tg o = some t →
    t.square ∈ squares ∧ r.tar[index o]! = index t.square ∧ r.kind[index o]! = pieceIndex t.kind
  raw : ∀ o ∈ origins, ∀ t, tg o = some t → ∀ s ∈ squares,
    r.prices[64*index o+index s]!.toNat =
      if o.2=1 ∧ t.kind ≠ pawn then promotionCost s t else Chess.Cpp.distance t.kind s t.square
  promoted : ∀ k : Kind, k ≠ pawn → ∀ s ∈ squares, ∀ x ∈ squares,
    BitSearch.distance r.g (pieceIndex k) (index s) (index x) = Chess.Cpp.distance k s x

structure Pieces (b : BitSearch.Board) (p : Pos) (l : Labels) (pending : Option Bool) : Prop where
  captured : ∀ o ∈ origins, findWhite p l o = none →
    b.pos (index o) = 64 ∧ involved pending o = false
  living : ∀ o ∈ origins, ∀ s k, findWhite p l o = some (s,k) →
    b.pos (index o) = index s ∧ b.kind (index o) = pieceIndex k
  rights : ∀ sh : Bool, (b.flags &&& (if sh then 2 else 1) != 0) = p.rights white sh

variable {r : BitSearch.Config} {b : BitSearch.Board} {tg : Targets} {p : Pos}
    {l : Labels} {pen : Option Bool} {o s : Sq} {k : Kind} {t : Target}

theorem unit_eq (rates : Rates r tg) (ho : o ∈ origins) (goal : tg o = some t)
    (kind : b.kind (index o) = pieceIndex k) (hs : s ∈ squares) :
    r.cost b (index o) (index s) = unitCost t o k s := by
  obtain ⟨ht,atSq,atK⟩ := rates.targets o ho t goal
  have it : index t.square ≠ 64 := Nat.ne_of_lt (square_lt ht)
  have isq : index s ≠ 64 := Nat.ne_of_lt (square_lt hs)
  have so : 8 ≤ index o ↔ o.2=1 := by have := code_bounds ho; unfold index; arith
  simp only [BitSearch.Config.cost,atSq,atK,beq_iff_eq,it,isq,if_false,kind,
    rates.raw o ho t goal s hs, Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,
    so,ne_eq,pawn_eq,piece_eq,unitCost]
  by_cases pawnId : o.2 = 1
  · by_cases pk : k=pawn
    · subst k
      by_cases dk : t.kind=pawn
      · simp [pawnId,dk]
      · simp [pawnId,dk]
    · by_cases type : k=t.kind
      · subst k
        simp [pawnId,pk,rates.promoted t.kind pk s hs t.square ht]
      · simp [pawnId,pk,type]
  · simp [pawnId]

theorem missing_eq (rates : Rates r tg) (ho : o ∈ origins) (goal : tg o = none) (x : Nat) :
    r.cost b (index o) x = 0 := by simp [BitSearch.Config.cost,rates.missing o ho goal]

theorem broken_eq (pieces : Pieces b p l pen) (h : mode r.cm pen) :
    broken r b pen.isSome = !(possibleCastle p pen) := by
  cases pen with
  | none => rfl
  | some sh =>
    simp only [broken,possibleCastle,h sh rfl,← pieces.rights sh]
    simp [bne]

theorem find_valid (f : findWhite p l o=some (s,k)) : s ∈ squares := by
  unfold findWhite at f
  obtain ⟨u,fnd,eq⟩ := Option.map_eq_some'.mp f
  have a := List.mem_of_find?_eq_some fnd
  have h : u=s := congrArg Prod.fst eq
  rwa [← h]

theorem bill_eq (rates : Rates r tg) (pieces : Pieces b p l pen) (e : mode r.cm pen)
    (ho : o ∈ origins) :
    bill r b pen.isSome (index o) = contribution tg p l pen o := by
  unfold contribution
  cases goal : tg o with
  | none => simp [bill,rates.missing o ho goal]
  | some t =>
    obtain ⟨ht,tar,_⟩ := rates.targets o ho t goal
    have it : index t.square ≠ 64 := Nat.ne_of_lt (square_lt ht)
    simp only [bill]
    rw [tar, if_neg (fun a => it (beq_iff_eq.mp a))]
    cases found : findWhite p l o with
    | none =>
      obtain ⟨gone,unchanged⟩ := pieces.captured o ho found
      simp only [gone,fromSquare,joint_eq e ho,unchanged,Bool.false_eq_true,
        if_false,BitSearch.Config.cost,tar,beq_iff_eq,it,corridor]
      simp
    | some cell =>
      rcases cell with ⟨a,z⟩
      have ha := find_valid found
      obtain ⟨pos,kind⟩ := pieces.living o ho a z found
      simp only [pos,from_eq e ho a,unit_eq rates ho goal kind (loc_mem ha),Chess.Cpp.priceAt,
        surcharge,joint_eq e ho]
      cases pen with
      | none => simp [lane]
      | some sh =>
        simp only [corridor_eq (e sh rfl) ha,Option.isSome_some,Bool.true_and,
          Bool.and_eq_true,beq_iff_eq,index_eq ha ht,decide_eq_true_eq]


theorem need_eq (rates : Rates r tg) (pieces : Pieces b p l pen) (e : mode r.cm pen) :
    BitSearch.need r b pen.isSome = Chess.Cpp.need tg p l pen := by
  have row : (List.range 16).map (bill r b pen.isSome) =
      origins.map (contribution tg p l pen) := by
    rw [slots,List.map_map]
    exact List.map_congr_left (fun _ ho => bill_eq rates pieces e ho)
  rw [need_sum,broken_eq pieces e,row,Chess.Cpp.need]
  cases pen.isSome <;> cases possibleCastle p pen <;> rfl

theorem dNeed_eq {c : Chess.Cpp.Config} {n : Node} (rates : Rates r c.tg)
    (pieces : Pieces b n.p n.l n.pending) (e : mode r.cm n.pending) :
    BitSearch.need r b n.pending.isSome = dNeed c n :=
  need_eq rates pieces e

#print axioms unit_eq
#print axioms bill_eq
#print axioms dNeed_eq
end BitSearch.Correct
