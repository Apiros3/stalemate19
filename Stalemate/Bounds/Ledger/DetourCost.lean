import Stalemate.Bounds.Ledger.Charges
import Stalemate.Bounds.Ledger.RookDetour
import Stalemate.Bounds.Ledger.OfficerDistance
namespace Chess.Ledger
open Kind Endpoint
noncomputable section
variable {q : Pos} {l : Labels} {roof : Nat} {cs : Option Bool} {m : Placement q}

def corridor (m : Placement q) (l : Labels) (cs : Option Bool) : Prop :=
  (cs=some false ∧ m.occ (1,0) ∧ (l (1,0)).origin=(1,0)) ∨
  ∃ i x j, (i=0 ∨ i=7) ∧ j ≠ 0 ∧ j ≠ 4 ∧ j ≠ 7 ∧ x < 8 ∧ j < 8 ∧
    m.occ (x,0) ∧ (l (x,0)).origin=(i,0) ∧ m.occ (j,0) ∧ (l (j,0)).origin=(j,0) ∧
    mid (refSquare cs (i,0)).1 x j

instance decCorridor : Decidable (corridor m l cs) :=
  decidable_of_iff ((cs=some false ∧ m.occ (1,0) ∧ (l (1,0)).origin=(1,0)) ∨
    ∃ i ∈ [0,7], ∃ x ∈ List.range 8, ∃ j ∈ List.range 8,
      (i=0 ∨ i=7) ∧ j ≠ 0 ∧ j ≠ 4 ∧ j ≠ 7 ∧ x < 8 ∧ j < 8 ∧
      m.occ (x,0) ∧ (l (x,0)).origin=(i,0) ∧ m.occ (j,0) ∧ (l (j,0)).origin=(j,0) ∧
      mid (refSquare cs (i,0)).1 x j)
    (or_congr Iff.rfl ⟨fun ⟨i,_,x,_,j,_,h⟩ => ⟨i,x,j,h⟩,fun ⟨i,x,j,h⟩ =>
      ⟨i,by simpa using h.1,x,List.mem_range.mpr h.2.2.2.2.1,
       j,List.mem_range.mpr h.2.2.2.2.2.1,h⟩⟩)


def extra (m : Placement q) (l : Labels) (cs : Option Bool) : Int :=
  if corridor m l cs then 2 else 0

theorem charge_one (g : Valid roof q.board l) (sh : Shared cs q l)
    (compatible : Compatible m l cs) {s : Sq} (hs : s ∈ squares)
    (placed : m.occ s) {z : Kind} (atS : q.board s = some (white,z))
    (price : trip officerDistance cs s (l s).origin z + 2 ≤ (l s).paid) :
    total (costAt m l cs officerDistance) + count (unseen m) + 2 ≤ mass roof .labor q.board l := by
  unfold count; rw [add_total]
  apply excess (local_spent g sh officerDistance_admissible compatible) hs
  simp [costAt,placed,atS,flag,unseen,white,value]
  omega

theorem charge_return (g : Valid roof q.board l) (sh : Shared cs q l)
    (compatible : Compatible m l cs) {j : Nat} (hj : j < 8)
    (a : j ≠ 0) (b : j ≠ 4) (c : j ≠ 7)
    (placed : m.occ (j,0)) (home : (l (j,0)).origin=(j,0)) (paid : 2 ≤ (l (j,0)).paid) :
    total (costAt m l cs officerDistance) + count (unseen m) + 2 ≤ mass roof .labor q.board l := by
  have on : (j,0) ∈ squares := (mem_squares _).mpr ⟨hj,by simp⟩
  obtain ⟨z,occ⟩ := m.partialOcc _ placed
  apply charge_one g sh compatible on placed occ
  have ref : refSquare cs (j,0) = (j,0) := by
    cases cs with
    | none => rfl
    | some k => cases k <;> simp [refSquare,corner,a,b,c]
  have cost : refCost cs (j,0) = 0 := by cases cs <;> simp [refCost,b]
  simpa only [trip,home,if_true,cost,ref,officerDistance_admissible.1 z _ on,Nat.zero_add] using paid

theorem detour_bound (g : Valid roof q.board l) (sh : Shared cs q l)
    (long : Detour cs q l) (rookD : RookDetour cs q l) (compatible : Compatible m l cs) :
    total (costAt m l cs officerDistance) + count (unseen m) + extra m l cs ≤
      mass roof .labor q.board l := by
  unfold extra
  split
  · next trigger =>
    rcases trigger with ⟨mode,occ,home⟩|⟨i,x,j,side,a,b,c,hx,hj,r,rt,u,ut,cross⟩
    · obtain ⟨z,atB⟩ := m.partialOcc _ occ
      exact charge_return g sh compatible (by decide : 1<8) (by decide) (by decide)
        (by decide) occ home (long mode _ atB home)
    · obtain ⟨z,atR⟩ := m.partialOcc _ r
      obtain ⟨y,atU⟩ := m.partialOcc _ u
      have ez := (officer_journey (g.path _ _ atR) (by rw [rt])).2.1
      have isR : z=rook := by rw [ez,rt]; rcases side with rfl|rfl <;> decide
      rw [isR] at atR
      rcases rookD i x j y side a b c atR rt atU ut cross with spent|stepped
      · apply charge_one g sh compatible ((mem_squares _).mpr ⟨hx,by simp⟩) r atR
        have zero : refCost cs (i,0) = 0 := by
          cases cs <;> rcases side with rfl|rfl <;> rfl
        have orthogonal : orth (refSquare cs (i,0)) (x,0) = true := by
          cases cs with
          | none => simp [refSquare,orth]
          | some t => cases t <;> rcases side with rfl|rfl <;> simp [refSquare,orth,corner,transit,back,white]
        simp [trip,rt,zero,officerDistance,quickTravel,orthogonal]
        split <;> omega
      · exact charge_return g sh compatible hj a b c u ut stepped
  · simpa using spent_bound g sh officerDistance_admissible compatible
#print axioms detour_bound
end
end Chess.Ledger
