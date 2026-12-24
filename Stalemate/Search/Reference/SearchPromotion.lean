import Stalemate.Search.Reference.SearchTarget
import Stalemate.Search.Reference.SearchSetup
import Stalemate.Generation.Keys.KeyFacts
import Stalemate.Bounds.Ledger.JourneyLoops

/-! The sixteen signature fields encode both rook and queen promotions
    with tag 1. A queen needs tag 4 in the exact search. -/
namespace Chess.Cpp
open Ledger Kind Reconstruct

variable {q : Pos} {l : Labels} {s i j : Sq} {z : Kind} {row : Array Int}

def queenAt (q : Pos) (l : Labels) (i : Sq) : Bool :=
  decide (i.2=1) && (findWhite q l i).any (fun p => decide (p.2=queen))

def corrected (q : Pos) (l : Labels) (i : Sq) :=
  if queenAt q l i then field q l i + 192 else field q l i

theorem field_find (q : Pos) (l : Labels) (i : Sq) :
    field q l i = ((findWhite q l i).map (fun p => encode i p.1 p.2)).getD (-1) := by
  unfold field findWhite
  cases squares.find? _ <;> rfl

theorem code_bounds (hi : i ∈ origins) : i.1 < 8 ∧ (i.2=0 ∨ i.2=1) ∧ index i < 16 := by
  simp only [origins,List.mem_append,List.mem_map,files,List.mem_range] at hi
  rcases hi with ⟨x,h,rfl⟩|⟨x,h,rfl⟩ <;> simp [index,h] <;> arith

theorem raw_field (sig : row.toList.take 16=signature q l) (hi : i ∈ origins) :
    row[index i]?=some (field q l i) := by
  rw [←Array.getElem?_toList,←List.getElem?_take_of_lt (code_bounds hi).2.2,sig,
    signature,List.getElem?_map,index,Nat.mul_comm 8,Keys.at_origin hi]
  rfl

theorem code_inj (hi : i ∈ origins) (hj : j ∈ origins) (eq : index i=index j) : i=j := by
  have a : origins[index i]?=some i := by rw [index,Nat.mul_comm,Keys.at_origin hi]
  have b : origins[index j]?=some j := by rw [index,Nat.mul_comm,Keys.at_origin hj]
  rw [eq,b] at a
  exact Option.some.inj a.symm

private theorem unpack (hs : s ∈ squares) (tag : Nat) :
    decodeSq (tag*64 + 8*s.2 + s.1)=s ∧ (tag*64 + 8*s.2 + s.1)/64=tag := by
  obtain ⟨x,y⟩ := (mem_squares _).mp hs
  constructor
  · apply Prod.ext <;> simp only [decodeSq] <;> arith
  · arith

private theorem decode_born (hs : s ∈ squares) (zero : i.2=0) (kind : z=baseKind i.1) :
    decodeTarget i (encode i s z)=some ⟨s,z⟩ := by
  obtain ⟨pos,tag⟩ := unpack hs 0
  simp at pos tag
  simp only [zero,encode,show ¬(0:Nat)=1 by decide,false_and,if_false,Nat.zero_add]
  rw [decodeTarget,if_neg (by arith),Int.toNat_ofNat,pos,tag]
  simp [zero,kind]

private theorem decode_pawn (hs : s ∈ squares) (one : i.2=1) (ok : z≠king) :
    decodeTarget i (if z=queen then encode i s z + 192 else encode i s z)=some ⟨s,z⟩ := by
  have h0 := unpack hs 0
  have h1 := unpack hs 1
  have h2 := unpack hs 2
  have h3 := unpack hs 3
  have h4 := unpack hs 4
  have add : (↑(64+8*s.2+s.1 : Nat) : Int) + 192 = ↑(256+8*s.2+s.1 : Nat) := by arith
  simp at h0 h1 h2 h3 h4
  cases z <;> first
    | contradiction
    | simp [encode,one,decodeTarget,add,h0,h1,h2,h3,h4,-Int.natCast_add,-Int.natCast_mul]

theorem decode_correct (good : Valid 5 q.board l) (i : Sq) :
    decodeTarget i (corrected q l i)=actual q l i := by
  unfold corrected queenAt actual
  rw [field_find]
  cases f : findWhite q l i with
  | none => simp [decodeTarget]
  | some pair =>
    obtain ⟨s,k⟩ := pair
    obtain ⟨hs,own,orig⟩ := findWhite_info f
    have path := good.path _ _ own
    subst i
    rcases (white_base path).2 with rank|rank
    · simpa [rank] using decode_born hs rank (officer_journey path rank).2.1
    · have nk : k≠king := by
        intro eq; subst k; rw [king_identity good own] at rank; contradiction
      simpa [rank] using decode_pawn hs rank nk

theorem queen_data (mark : queenAt q l i=true) :
    i.2=1 ∧ (64 ≤ field q l i ∧ field q l i < 128) ∧
      ∃ s ∈ squares, q.board s=some (white,queen) ∧ (l s).origin=i := by
  unfold queenAt at mark
  rw [field_find]
  cases e : findWhite q l i with
  | none => simp [e] at mark
  | some pair =>
    obtain ⟨s,k⟩ := pair
    simp [e] at mark
    obtain ⟨rank,rfl⟩ := mark
    obtain ⟨hs,occ,orig⟩ := findWhite_info e
    refine ⟨rank,?_,s,hs,occ,orig⟩
    have data := (mem_squares _).mp hs
    simp [encode,rank]; arith

theorem only_one_tag (good : Valid 5 q.board l) (cap : mass 5 .labor q.board l ≤ 9)
    (mark : queenAt q l i=true) (tag : 64 ≤ field q l j ∧ field q l j < 128) : j=i := by
  obtain ⟨rank,_,s,hs,occ,os⟩ := queen_data mark
  rw [field_find] at tag
  cases f : findWhite q l j with
  | none => simp [f] at tag
  | some pair =>
    obtain ⟨t,k⟩ := pair
    obtain ⟨ht,own,ot⟩ := findWhite_info f
    have prom : j.2=1 ∧ k≠pawn := by
      apply Decidable.byContradiction
      intro bad
      have data := (mem_squares _).mp ht
      simp [f,encode,bad] at tag
      arith
    have eq := promotion_unique good cap hs ht occ own (os.symm ▸ rank)
      (ot.symm ▸ prom.1) (by decide) prom.2
    rw [←ot,←os,eq]

end Chess.Cpp
