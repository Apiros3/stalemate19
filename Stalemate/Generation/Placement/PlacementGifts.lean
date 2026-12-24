import Stalemate.Constructive.Lists
import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Placement.PlacementEnd
import Stalemate.Generation.Branch.Pruning
namespace Chess.Generator.Cpp
open Kind Ledger PawnPath Endpoint Reconstruct Branch
noncomputable section

theorem lower {f x : Nat} (a : f<8) (b : x<8) (r : Nat) :
    minOffers f x r ≤ table (landing true) f r x := by
  induction r generalizing x with
  | zero => simp [table,minOffers,dx]; arith
  | succ r ih =>
    cases r with
    | zero => rw [table]; unfold minOffers dx; split <;> arith
    | succ r =>
      have stay := ih b
      rw [table]
      refine Nat.le_min.mpr ⟨?_,Nat.le_min.mpr ⟨?_,?_⟩⟩
      · unfold minOffers at stay ⊢; arith
      · split
        · have left := ih (x:=x-1) (by arith)
          unfold minOffers dx at left ⊢
          unfold landing at left ⊢; split <;> first | arith | split <;> arith
        · unfold minOffers dx; arith
      · split
        · have right := ih (x:=x+1) (by arith)
          unfold minOffers dx at right ⊢
          unfold landing at right ⊢; split <;> first | arith | split <;> arith
        · unfold minOffers dx; arith

theorem eraseSum {i : Sq} {ids : List Sq} (charge : Sq → Nat) (hi : i ∈ ids) :
    (ids.map charge).sum = ((ids.erase i).map charge).sum + charge i := by
  induction ids with
  | nil => contradiction
  | cons a ids ih =>
    by_cases eq : a=i
    · subst a; simp [Nat.add_comm]
    · have tail := ih ((List.mem_cons.mp hi).resolve_left (Ne.symm eq))
      rw [List.erase_cons_tail (by simpa using eq : ¬(a == i) = true)]
      simp only [List.map_cons,List.sum_cons,tail,Nat.add_assoc]

theorem minimum {q : Pos} {l : Labels} (m : Placement q) (g : Valid 5 q.board l) :
    total (offerAt m l) ≤ (drops true (signature q l) : Int) := by
  let ids := Keys.active (signature q l)
  let charge := fun a => dropAt true a (Keys.get (signature q l) a)
  have cover : ∀ t ∈ squares, q.board t=some (white,pawn) → (l t).origin ∈ ids :=
    fun _ ht here => (Keys.endpoint_origin g ht here).1
  have matchCost : ∀ t ∈ squares, q.board t=some (white,pawn) →
      minOffers (l t).origin.1 t.1 t.2 ≤ charge (l t).origin := by
    intro t ht here
    obtain ⟨file,row,_⟩ := journey_pawn_travel (g.path _ _ here)
    have small := (code ht row Kind.pawn).1.mpr rfl
    simp only [charge,dropAt,Keys.position g ht here,Keys.dest_encode _ _ ht,row,small,and_self,
      if_true,drop]
    exact lower file ((mem_squares _).mp ht).1 _
  have nd := squares_once
  unfold total
  change _ ≤ ((ids.map charge).sum : Int)
  generalize ids = ys at cover ⊢
  generalize squares = xs at nd cover matchCost ⊢
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨outside,unique⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons]
    have tail (us : List Sq) := fun h => ih (ys:=us) unique h (fun a ha => matchCost a (by simp [ha]))
    by_cases present : m.occ x
    · obtain ⟨z,here⟩ := m.partialOcc x present
      simp only [offerAt,if_pos present,here,sacrifices]
      by_cases isPawn : z=pawn
      · subst z
        have live := cover x (by simp) here
        have eq := eraseSum charge live
        have lim := matchCost x (by simp) here
        have bound := tail (ys.erase (l x).origin) (by
          intro t ht atT
          have ne : (l t).origin ≠ (l x).origin :=
            fun e => outside ((g.distinct _ _ _ _ atT here e) ▸ ht)
          exact (List.finite_mem_erase_of_ne ne).mpr (cover t (by simp [ht]) atT))
        simp only [if_true]; arith
      · simp only [if_neg isPawn,Int.natCast_zero,Int.zero_add]
        exact tail ys (fun a h => cover a (by simp [h]))
    · simp only [offerAt,if_neg present,Int.zero_add]
      exact tail ys (fun a h => cover a (by simp [h]))

theorem Ready.drops_le {q : Pos} {l : Labels} {cs : Option Bool} {s : State}
    (r : Ready q l cs s) (g : Valid 5 q.board l) :
    s.d ≤ drops true (signature q l) := by
  obtain ⟨n,f⟩ := r.witness
  have price := minimum n.view g
  rw [f.faithful.gifts,←f.gifts] at price
  exact Int.ofNat_le.mp price

#print axioms Ready.drops_le
end
end Chess.Generator.Cpp
