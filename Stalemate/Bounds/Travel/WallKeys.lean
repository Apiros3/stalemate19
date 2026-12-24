import Stalemate.Bounds.Travel.WallBarrier
import Stalemate.Generation.Keys.KeyFacts

/-! Extract the permanent pawn walls from ordinary survivor fields. -/
namespace Chess.Routes
open Kind Ledger Reconstruct

def wallFiles (xs : List Nat) (d : Bool) := if d then 3::xs else xs
def wallKey (xs : List Nat) (d : Bool) (key : List Int) : Bool :=
  (wallFiles xs d).all fun x => decide (Keys.get key (x,1) = (↑(8+x : Nat) : Int))

variable {xs : List Nat} {d : Bool} {q : Pos} {l : Labels}

theorem readPawn (good : Valid 5 q.board l) {x : Nat} (hx : x<8)
    (same : Keys.get (signature q l) (x,1) = (↑(8+x : Nat) : Int)) :
    q.board (x,1)=some (white,pawn) := by
  have origin : (x,1) ∈ origins :=
    List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩)
  obtain ⟨s,hs,z,piece,label,eq⟩ := Keys.survivor origin (show 0 ≤ Keys.get (signature q l) (x,1) by omega)
  have target : s=(x,1) := by
    rw [←eq,same]
    simp only [Keys.dest,xy,Int.toNat_ofNat]
    apply Prod.ext <;> simp only <;> omega
  have cost := Keys.position good hs piece
  rw [label,same] at cost
  have pawnHere : z=pawn := by
    by_cases e : z=pawn
    · exact e
    · cases z <;> simp [encode] at cost e <;> omega
  rw [←target,piece,pawnHere]

theorem heldKey (good : Valid 5 q.board l) (h : wallKey xs d (signature q l)=true) :
    Held (wallMask xs d) q := by
  rintro ⟨x,r⟩ hs marked
  obtain ⟨rank,mem⟩ := of_decide_eq_true marked
  change r=1 at rank
  subst r
  have sel : x ∈ wallFiles xs d := by
    change x ∈ xs ∨ d=true ∧ x=3 at mem
    cases d <;> simp [wallFiles] at mem ⊢ <;> simp_all [or_comm]
  exact ⟨rfl,readPawn good ((mem_squares _).mp hs).1
    (of_decide_eq_true (List.all_eq_true.mp h x sel))⟩

#print axioms heldKey
end Chess.Routes
