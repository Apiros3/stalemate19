import Stalemate.Generation.Placement.PlacementTies
import Stalemate.Search.Reference.SearchPlan
namespace Chess.Generator.Cpp
open Kind Ledger PawnPath Endpoint Reconstruct Branch
noncomputable section

variable {p q : Pos} {l out : Labels} {cs : Option Bool} {allDrops : Nat}
    {n : Node q} {s : State} {ms : List Move}

theorem taggedShare (pl : Chess.Cpp.Plans cs p l ms q out) (g : Valid 5 p.board l)
    (clean : Pristine p l) {done : Option Bool} (share : Shared done p l) :
    Shared (cs.or done) q out := by
  induction pl generalizing done with
  | nil => exact share
  | @cons p q l out m ms k rem ok tail ih =>
    have next := ih (valid_step g ok) (pristine_step clean ok) (shared_step g clean share ok)
    unfold Chess.Cpp.earlier; split
    · next e =>
      have none := Chess.Cpp.castle_last ok e.1 e.2 tail.permitted
      rw [none,advanceCastle,if_pos e] at next
      exact next
    · next e =>
      rw [advanceCastle,if_neg e] at next
      exact next

theorem initialShare (pl : Chess.Cpp.Plans cs p birth ms q l) (first : p=start ∨ p=darkStart) :
    Shared cs q l := by
  have clean : Pristine p birth := by rcases first with rfl|rfl <;> exact pristine_start
  have share : Shared none p birth := by rcases first with rfl|rfl <;> exact shared_start
  have good : Valid 5 p.board birth := by rcases first with rfl|rfl <;> exact initial_valid _
  have a := taggedShare pl good clean share
  cases cs <;> exact a

theorem totalSupport (g : Valid 5 q.board l) (f : Sq → Int) (pos : ∀ u, 0≤f u)
    (off : ∀ u ∈ squares, ¬Friendly q u → f u=0) :
    total f = ((Keys.survivors (signature q l)).map f).sum := by
  let live := squares.filter fun u => decide (Friendly q u)
  have eq : total f = (live.map f).sum := by
    unfold total live
    generalize squares = xs at *
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have tail := ih (fun u hu => off u (by simp [hu]))
      simp only [List.filter_cons,List.map_cons,List.sum_cons]
      split
      · simp [tail]
      · next no =>
        rw [off a (by simp) (fun e => no (decide_eq_true e)),Int.zero_add,tail]
  have iffLive (u : Sq) : u ∈ live ↔ u ∈ Keys.survivors (signature q l) := by
    simp [live,Keys.survivor_iff g]
  rw [eq]
  exact Int.le_antisymm
    (subset_cost (List.Pairwise.filter _ squares_once) (fun u => (iffLive u).mp)
      (fun _ _ => Int.le_refl _) pos)
    (subset_cost (Keys.survivors_nodup _ _) (fun u => (iffLive u).mpr)
      (fun _ _ => Int.le_refl _) pos)

theorem Ready.white (r : Ready q l cs s) (v : Real q l cs allDrops) :
    s.w + Keys.spend (signature q l) cs = 9 := by
  obtain ⟨n,f⟩ := r.witness
  let cost := costAt n.view l cs officerDistance
  have pos : ∀ u, 0≤cost u := by
    intro u; unfold cost costAt; split
    · split <;> omega
    · omega
  have off : ∀ u ∈ squares, ¬Friendly q u → cost u=0 := by
    intro u _ no; exact if_neg (fun a => no (n.view.partialOcc u a))
  have charges := totalSupport v.ok.valid cost pos off
  have fits := f.faithful.price
  rw [charges,←f.money,Keys.survivors,List.map_map] at fits
  have same : ∀ ids : List Sq, ids ⊆ Keys.active (signature q l) →
      (ids.map (cost ∘ Keys.endpoint (signature q l))).sum =
        ((ids.map (Keys.fare (signature q l) cs)).sum : Int) := by
    intro ids
    induction ids with
    | nil => intro; rfl
    | cons a ids ih =>
      intro sub
      have tail := ih (fun _ ha => sub (List.mem_cons_of_mem _ ha))
      have mem := sub (show a ∈ a::ids by simp)
      obtain ⟨ht,orig,z,here⟩ := Keys.located mem
      have fare := Keys.fare_at (cs:=cs) v.ok.valid ht here
      rw [orig] at fare
      have occ := r.all _ ht ⟨z,here⟩
      rw [f.occ] at occ
      simp only [List.map_cons,List.sum_cons,tail,Int.natCast_add,Function.comp_apply,
        cost,costAt,if_pos occ,here,orig,fare]
  rw [same _ (fun _ ha => ha)] at fits
  unfold Keys.spend; omega

#print axioms initialShare
#print axioms Ready.white
end
end Chess.Generator.Cpp
