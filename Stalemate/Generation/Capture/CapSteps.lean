import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Capture.CapTables
/-! All-origin edge bound, covering impossible origin/kind combinations
    without transferring any credit from them. The only free castling
    move is the original rook's transfer, proved in CapTables. -/
namespace Chess.Post.Capture
open Ledger Cpp Kind
variable {f : Surface} {p : Pos} {k : Kind} {m : Move} {s t : Sq}

theorem king_seed (hs : s ∈ squares) (endSq : s=(6,7) ∨ s=(2,7)) (a : Tag) :
    rate f s king a ≤ rate f t king a + 2 := by
  cases a with
  | none => simp [rate]
  | some o =>
    have bound := (Nat.le_min.mp ((ordinary f king o.1).seeded s hs)).2
    have small : seed king o.1 s ≤ 2 := by
      simp [seed,endSq]
      split <;> decide
    simp only [rate,show king≠pawn by decide,false_and,if_false]
    arith

theorem castle (f : Surface) (ok : allowed p k m=true) (side : p.turn=black)
    (yes : isCastle k m=true) (a : Sq) :
    sheet (metric f) m.dst (bornKind p k m) a ≤
    sheet (metric f) m.src k a + Victim.stepCost f.death k m := by
  obtain ⟨rfl,_,dest,_⟩ := castle_info ok yes
  rw [side] at dest
  have endSq : m.dst=(6,7) ∨ m.dst=(2,7) := by rw [dest]; cases short m <;> decide
  have tag : bornKind p king m=king := by simp [bornKind,promotes]
  rw [tag,Victim.stepCost,if_pos (.inl yes)]
  exact king_seed (moveData ok).2.1 endSq _

theorem no_change (hs : s ∈ squares) (ht : t ∈ squares)
    (allowedPawn : k=pawn → t.2 ≠ 0) (a : Tag) :
    rate f t k a ≤ rate f s k a + arc f k s t := by
  have cap := bounded f ht k a
  cases a with
  | none =>
    by_cases bad : k=king ∨ k=pawn
    · simp only [rate,if_pos bad]; arith
    simp only [rate,if_neg bad]
    exact (extra f k).closed _ hs _ ht
  | some o =>
    by_cases bad : k=pawn ∧ (s.2=0 ∨ o.2≠1 ∨ 8≤o.1)
    · rw [show rate f s k (some o)=Wave.top by rw [rate,if_pos bad]]
      arith
    have good : ¬(k=pawn ∧ (t.2=0 ∨ o.2≠1 ∨ 8≤o.1)) := by
      rintro ⟨pawnMove,h|h⟩
      · exact allowedPawn pawnMove h
      · exact bad ⟨pawnMove,.inr h⟩
    rw [rate,if_neg good,rate,if_neg bad]
    exact (ordinary f k o.1).closed _ hs _ ht

theorem promotes_edge (f : Surface) (hs : s ∈ squares) (ht : t ∈ squares)
    (last : t.2=0) (np : k≠pawn) (nk : k≠king) (a : Sq) :
    sheet (metric f) t k a ≤ sheet (metric f) s pawn a + arc f pawn s t := by
  let o := mirrorSq a
  have pawnTag : ticket a pawn=some o := by simp [ticket,o]
  simp only [sheet,metric,pawnTag]
  by_cases bad : pawn=pawn ∧ (s.2=0 ∨ o.2≠1 ∨ 8≤o.1)
  · have bound := bounded f ht k (ticket a k)
    rw [show rate f s pawn (some o)=Wave.top by rw [rate,if_pos bad]]
    arith
  have info : o.2=1 ∧ o.1<8 := by have clear : ¬(s.2=0 ∨ o.2≠1 ∨ 8≤o.1) := fun h => bad ⟨rfl,h⟩; arith
  have tag : ticket a k=none := if_pos ⟨info.1,np⟩
  have mem : o.1 ∈ files := List.mem_range.mpr info.2
  have paid := (ordinary f pawn o.1).closed s hs t ht
  have offer : shared f t ≤ plain f pawn o.1 t := by
    rw [shared,if_pos last]
    exact Wave.pick mem
  have new := (Nat.le_min.mp ((extra f k).seeded _ ht)).2
  rw [tag,rate,if_neg (not_or_intro nk np),rate,if_neg bad]
  arith

theorem legal (f : Surface) (ok : allowed p k m=true) (side : p.turn=black)
    (pre : Fixed f p) (post : Fixed f (after p k m)) (a : Sq) :
    sheet (metric f) m.dst (bornKind p k m) a ≤
    sheet (metric f) m.src k a + Victim.stepCost f.death k m := by
  by_cases yes : isCastle k m=true
  · exact castle f ok side yes _
  have fee : Victim.stepCost f.death k m = arc f k m.src m.dst := by
    rw [actual_arc ok side pre post yes]
    simp [Victim.stepCost,yes,weight]
  rw [fee]
  obtain ⟨hs,ht,_⟩ := moveData ok
  rw [bornKind]
  split
  · next pr =>
    have data := ok
    simp only [allowed,Bool.and_eq_true,if_pos pr,decide_eq_true_eq] at data
    have promo := data.1.1.2
    simp [promotes,side,black,back] at pr
    rw [pr.1]
    exact promotes_edge f hs ht pr.2 promo.1 promo.2 _
  · next no =>
    have normal : k=pawn → m.dst.2≠0 := by
      intro pawnMove last
      exact no (by simp [promotes,side,black,back,pawnMove,last])
    exact no_change hs ht normal _

#print axioms legal
end Chess.Post.Capture
