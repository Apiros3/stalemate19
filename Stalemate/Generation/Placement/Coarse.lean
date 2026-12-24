import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Placement.Pricing
namespace Chess.Generator.Cpp
open Kind Ledger PawnPath Endpoint Reconstruct
variable {o p q : Pos} {xs ys : List Move} {l out : Labels} {k : Kind} {m : Move}

private theorem captured
    (ok : allowed p pawn m=true) (turn : p.turn=white)
    (ne : m.src.1≠m.dst.1) (low : 1 ≤ m.src.2) :
    (landing true m.dst.1 m.dst.2 : Int) ≤
      val (victim p pawn m) (p.board (victim p pawn m)) (l (victim p pawn m)) := by
  have good := ok
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at good
  have dst := (mem_squares _).mpr good.1.1.1.1.1.2
  have ps : pawnOK p m=true := good.1.2
  simp only [pawnOK,if_neg ne,nextRank,turn,white,if_true,Bool.and_eq_true,decide_eq_true_eq] at ps
  have rank := ps.1.1
  by_cases ep : takeEP p pawn m=true
  · obtain ⟨_,_,taken,inside,_⟩ := ep_facts ok ep
    rw [turn] at taken
    have src : m.src.2=4 := by simpa [turn,white] using (of_decide_eq_true ep).2.2.2.2
    have hit : p.board (m.dst.1,m.src.2)=some (black,pawn) := taken
    rw [victim,if_pos ep,hit]
    change _ ≤ (points pawn (m.dst.1,m.src.2) : Int)
    rw [←rank]
    simp [src,points,landing]
  · have alive : (p.board m.dst).isSome = true := by simpa [ep] using ps.2
    have vin : victim p pawn m=m.dst := if_neg ep
    rcases enemy_only ok with none|⟨z,hit⟩
    · rw [vin] at none; simp [none] at alive
    · rw [vin,turn] at hit
      change p.board m.dst=some (black,z) at hit
      rw [vin,hit]
      exact Int.ofNat_le.mpr (capture_price dst (by arith) z)

theorem step
    (g : Valid 5 p.board l) (ok : allowed p k m=true) :
    sum (after p k m).board (record 5 p l k m) ≤ sum p.board l +
      (if p.turn then 0 else 1) := by
  rw [master_change 5 _ ok]
  have pos := val_nonneg (victim p k m) (p.board (victim p k m)) (l (victim p k m))
  have was := val_nonneg m.src (some (p.turn,k)) (l m.src)
  cases t : p.turn
  · have bill := charge ok t
    simp only [t,Bool.false_eq_true,if_false,val,Label.add,Int.natCast_add,Int.natCast_one] at pos was ⊢
    arith
  · have zeroExtra : extra p k m = 0 := by simp [extra,t]
    rw [zeroExtra]
    rw [t] at was
    by_cases pawnEnd : bornKind p k m = pawn
    case neg =>
      have zero (x : Label) : val m.dst (some (true,bornKind p k m)) x=0 := by
        cases h : bornKind p k m <;> first | rfl | contradiction
      rw [zero]
      arith
    have raw := ok
    simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at raw
    have pawnStart : k=pawn := by
      unfold bornKind at pawnEnd
      split at pawnEnd
      · next h => exact (of_decide_eq_true h).1
      · exact pawnEnd
    subst k
    have on : p.board m.src=some (white,pawn) := by
      simpa [t,white] using raw.1.1.1.1.2
    have inside := raw.1.1.1.1.1.1.1
    have low := (journey_pawn_travel (g.path _ _ on)).2.2.1
    have ps : pawnOK p m=true := raw.1.2
    rw [pawnEnd]
    have bound :
        drop true (l m.src).origin.1 m.dst ≤
          (drop true (l m.src).origin.1 m.src : Int) +
            val (victim p pawn m) (p.board (victim p pawn m)) (l (victim p pawn m)) := by
      unfold drop
      by_cases same : m.src.1=m.dst.1
      · simp only [pawnOK,if_pos same,t,home,front,nextRank,if_true,Bool.and_eq_true,
          Bool.or_eq_true,decide_eq_true_eq] at ps
        rw [←same]
        apply Int.le_trans _ (Int.le_add_of_nonneg_right pos)
        apply Int.ofNat_le.mpr
        rcases ps.2 with h|⟨⟨h,_⟩,j⟩
        · rw [←h]; exact rise low
        · rw [←j,h]
          exact Nat.le_trans (rise (r:=2) (by decide)) (rise (r:=1) (by decide))
      · have paid := captured (l:=l) ok t same low
        simp only [pawnOK,if_neg same,t,nextRank,if_true,one,Bool.and_eq_true,Bool.or_eq_true,
          decide_eq_true_eq] at ps
        apply Int.le_trans _ (Int.add_le_add_left paid _)
        rw [←ps.1.1,←Int.natCast_add]
        exact Int.ofNat_le.mpr (diagonal low inside ps.1.2)
    simp only [val,Label.add,if_true] at *
    arith

theorem travel
    (tail : Trace 5 p l ys q out) (g : Valid 5 p.board l) :
    sum q.board out ≤ sum p.board l +
      (↑((ys.length + (if p.turn then 0 else 1))/2 : Nat) : Int) := by
  induction tail with
  | nil => arith
  | @cons p _ _ _ _ _ _ ok _ ih =>
    have lim := ih (valid_step g ok)
    have h := step g ok
    cases t : p.turn <;> simp [after,t] at lim h ⊢ <;> arith

theorem bound (tr : Trace 5 o birth xs q l) (first : o=start ∨ o=darkStart) :
    sum q.board l ≤ (↑((xs.length+1)/2 : Nat) : Int) := by
  have good : Valid 5 o.board birth := by
    rcases first with rfl|rfl <;> exact initial_valid _
  have zero : sum o.board birth=0 := by rcases first with rfl|rfl <;> decide +kernel
  have lim := travel tr good
  rw [zero] at lim
  split at lim <;> arith


def costly (s : Sq) := (s.2=2 ∨ s.2=3) ∧ cheap false s.1 s.2=false

instance decCostly (t : Sq) : Decidable (costly t) := by unfold costly; infer_instance


theorem coarse (tr : Trace 5 p birth xs q l) (first : p=start ∨ p=darkStart)
    (g : Valid 5 q.board l) (length : xs.length ≤ 18) :
    (drops true (signature q l) : Int) + count (blockers (q:=q) 5) +
        count (fun s => Enemy q s ∧ costly s) ≤ 9 := by
  have lim := bound tr first
  have small : sum q.board l ≤ 9 := by arith
  apply Int.le_trans _ small
  apply Int.le_trans (Int.add_le_add (Int.add_le_add (pawn_budget g) (Int.le_refl _)) (Int.le_refl _))
  unfold count
  rw [add_total,add_total]
  apply mono_total
  intro t _
  cases eq : q.board t with
  | none => simp [-Classical.not_imp, Decidable.not_imp_iff_and_not,val,pawnValue,blockers,Enemy,flag,eq]
  | some man =>
    obtain ⟨c,k⟩ := man
    cases c
    · simp [-Classical.not_imp, Decidable.not_imp_iff_and_not,val,pawnValue,blockers,Enemy,flag,eq,middle,zone,costly,points,landing,black]
      repeat' first | arith | split
      all_goals rename_i a b c d; exact (d ⟨by arith,b.2⟩).elim
    · cases k <;> simp [-Classical.not_imp, Decidable.not_imp_iff_and_not,val,pawnValue,blockers,Enemy,flag,eq,black]

#print axioms coarse
end Chess.Generator.Cpp
