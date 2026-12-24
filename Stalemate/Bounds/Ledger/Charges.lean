import Stalemate.Bounds.Ledger.Tally
namespace Chess.Ledger
open Kind Endpoint
noncomputable section
variable {q : Pos} {l : Labels} {roof : Nat} {cs : Option Bool} {d : Table} {m : Placement q}

theorem local_spent (g : Valid roof q.board l) (sh : Shared cs q l) (ad : Admissible d)
    (compatible : Compatible m l cs) (s : Sq) (hs : s ∈ squares) :
    costAt m l cs d s + flag (unseen m s) ≤ value roof .labor s (q.board s) (l s) := by
  by_cases placed : m.occ s
  · obtain ⟨z,occ⟩ := m.partialOcc s placed
    have price := labor_cost g sh ad occ
    simp [costAt,occ,flag,unseen,placed,white,value,price]
  · by_cases own : Friendly q s
    · obtain ⟨z,occ⟩ := own
      have price := active_cost g sh occ (fun e => placed (compatible s hs z occ e))
      have own : Friendly q s := ⟨z,occ⟩
      simp [costAt,occ,flag,unseen,placed,own,white,value]; omega
    · simp only [costAt,if_neg placed,unseen,flag,own,false_and,if_false,Int.add_zero]
      cases q.board s with
      | none => exact Int.le_refl _
      | some a => obtain ⟨c,z⟩ := a; cases c <;> simp [value]

theorem spent_bound (g : Valid roof q.board l) (sh : Shared cs q l) (ad : Admissible d)
    (compatible : Compatible m l cs) :
    total (costAt m l cs d) + count (unseen m) ≤ mass roof .labor q.board l := by
  unfold count; rw [add_total]
  exact mono_total (local_spent g sh ad compatible)

theorem offered_bound (g : Valid roof q.board l) (hi : roof ≤ 5)
    (cheap : Cheap m roof l) :
    total (offerAt m l) + count (blockers (q:=q) roof) ≤ mass roof .arrivals q.board l := by
  unfold count; rw [add_total]
  change _ ≤ total (fun s => value roof .arrivals s (q.board s) (l s))
  apply mono_total
  intro s hs
  by_cases placed : m.occ s
  · obtain ⟨z,occ⟩ := m.partialOcc s placed
    have price := gift_cost g hi occ (fun e => cheap s hs placed (by rw [occ,e]))
    simp [offerAt,placed,occ,flag,blockers,Enemy,white,black,value,price]
  · simp only [offerAt,if_neg placed,Int.zero_add]
    cases h : q.board s with
    | none => simp [flag,blockers,Enemy,h,value]
    | some a =>
      obtain ⟨c,z⟩ := a
      cases c <;> simp [flag,blockers,middle,Enemy,h,value,black]
      split <;> omega

theorem loss_sum (q : Pos) (roof : Nat) (l : Labels) :
    mass roof .losses q.board l = (0 : Int) - count (Friendly q) := by
  have zero : (0:Int) = total (fun _ => 0) := by decide +kernel
  unfold count; rw [zero,sub_total]
  change total (fun s => value roof .losses s (q.board s) (l s)) = _
  congr 1; funext s
  cases h : q.board s with
  | none => simp [value,flag,Friendly,h]
  | some a =>
    obtain ⟨c,k⟩ := a
    cases c <;> simp [value,flag,Friendly,h,white]

theorem combined_sum (q : Pos) (roof : Nat) (l : Labels) :
    mass roof .combined q.board l =
    mass roof .labor q.board l + mass roof .arrivals q.board l + mass roof .losses q.board l := by
  have eq (mode : Mode) : mass roof mode q.board l =
      total (fun s => value roof mode s (q.board s) (l s)) := rfl
  simp only [eq,add_total]
  congr 1; funext s
  cases q.board s with
  | none => simp [value]
  | some a =>
    obtain ⟨c,k⟩ := a
    cases c <;> simp [value] <;> omega

/-- A single unavoidable local overrun of the lower bounds may also be charged. -/
theorem excess {f g : Weight} (every : ∀ s ∈ squares, f s ≤ g s)
    {a : Sq} (ha : a ∈ squares) (e : Int) (more : f a + e ≤ g a) :
    total f + e ≤ total g := by
  let u : Weight := fun s => if s=a then f a + e else f s
  have h : total u = total f - f a + u a :=
    replace_sum squares_once ha (fun x ne => by simp [u,ne])
  have b : total u ≤ total g := by
    apply mono_total; intro x hx
    by_cases eq : x=a
    · simpa [u,eq] using more
    · simpa [u,eq] using every x hx
  have ea : u a = f a + e := by simp [u]
  omega

#print axioms spent_bound
#print axioms offered_bound
end
end Chess.Ledger
