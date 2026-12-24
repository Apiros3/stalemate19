import Stalemate.Search.Reference.SearchDistance
import Stalemate.Search.Reference.SearchPlan
namespace Chess.Cpp
open Ledger Kind
variable {p : Pos} {k : Kind} {m : Move} {l : Labels} {s a : Sq} {goal : Target}

private theorem min_bound {x : Nat} {xs : List Nat} (mem : x ∈ xs) :
    xs.foldr min 99 ≤ x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl|later
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih later)

private theorem min_monotone {f g : Nat → Nat} {xs : List Nat}
    (all : ∀ x ∈ xs, f x ≤ g x+1) :
    (xs.map f).foldr min 99 ≤ (xs.map g).foldr min 99 + 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have base := all a (by simp)
    have rest := ih (fun x h => all x (by simp [h]))
    simp only [List.map_cons,List.foldr_cons]
    omega

theorem promotion_step (ok : allowed p pawn m=true) (side : p.turn=white) (t : Target) :
    promotionCost m.src t ≤ promotionCost m.dst t + 1 := by
  apply min_monotone
  intro i hi
  have hu : (i,7) ∈ squares := (mem_squares _).mpr ⟨List.mem_range.mp hi,by exact Nat.lt_succ_self _⟩
  have step := pawn_triangle ok side hu
  unfold promoteVia
  omega

theorem promotion_stop (hs : s ∈ squares) (r : s.2=7) (t : Target) :
    promotionCost s t ≤ distance t.kind s t.square := by
  have file : s.1 ∈ files := List.mem_range.mpr ((mem_squares _).mp hs).1
  have choose := min_bound (List.mem_map.mpr ⟨s.1,file,rfl⟩ :
      promoteVia s t s.1 ∈ files.map (promoteVia s t))
  have e : (s.1,7)=s := Prod.ext rfl r.symm
  rw [promoteVia,e,(distance_zero hs hs).mpr rfl,Nat.zero_add] at choose
  exact choose

theorem moveData (ok : allowed p k m=true) :
    m.src ∈ squares ∧ m.dst ∈ squares ∧ p.board m.src=some (p.turn,k) ∧ m.src≠m.dst := by
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at ok
  have occ := ok.1.1.1.1.2
  refine ⟨(mem_squares _).mpr ok.1.1.1.1.1.1,(mem_squares _).mpr ok.1.1.1.1.1.2,occ,?_⟩
  intro eq
  have land := ok.1.1.1.2
  simp [canLand,←eq,occ] at land

theorem unit_zero (hs : s ∈ squares) (a : Sq) (k : Kind) :
    unitCost ⟨s,k⟩ a k s=0 := by
  unfold unitCost
  have z : distance k s s=0 := (distance_zero hs hs).mpr rfl
  by_cases isPawn : k=pawn
  · subst k; simp [z]
  · simp [isPawn,z]

theorem officer_unit (np : k≠pawn) (same : k=goal.kind) (a s : Sq) :
    unitCost goal a k s = distance k s goal.square := by
  simp [unitCost,←same,np]

theorem promotion_legal (ok : allowed p k m=true)
    (typed : bornKind p k m = pawn ∨ bornKind p k m = goal.kind)
    (prom : promotes p.turn k m.dst=true) : m.promote=goal.kind := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
  have np := ok.1.1.2
  rw [if_pos prom,decide_eq_true_eq] at np
  simp [bornKind,prom,np.1] at typed
  exact typed

theorem pre_kind (_ok : allowed p k m=true)
    (typed : bornKind p k m = pawn ∨ bornKind p k m = goal.kind) :
    k=pawn ∨ k=goal.kind := by
  by_cases z : k=pawn
  · exact .inl z
  · simpa [bornKind,promotes,z] using typed

/-- The C++ delta uses the *old* type at the destination. At promotion
    this can only understate the real cost after updating the type. -/
theorem cost_step (ok : allowed p k m=true) (side : p.turn=white)
    (normal : isCastle k m≠true) (g : Valid 5 p.board l)
    (target : goal.square ∈ squares)
    (typed : bornKind p k m=pawn ∨ bornKind p k m=goal.kind) :
    let a := (l m.src).origin
    unitCost goal a k m.src ≤ unitCost goal a k m.dst + 1 ∧
    unitCost goal a k m.dst ≤ unitCost goal a (bornKind p k m) m.dst := by
  have all := moveData ok
  have atS := all.2.2.1
  rw [side] at atS
  by_cases pawnNow : k=pawn
  · subst k
    have file := (journey_pawn_travel (g.path _ _ atS)).2.1
    constructor
    · simp only [unitCost,file,if_true,ne_eq,not_true_eq_false,if_false]
      split
      · exact promotion_step ok side goal
      · exact pawn_triangle ok side target
    · by_cases promoted : promotes p.turn pawn m.dst = true
      · have newkind := promotion_legal ok typed promoted
        have np := ok
        simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at np
        have no := np.1.1.2
        rw [if_pos promoted,newkind,decide_eq_true_eq] at no
        have rank : m.dst.2=7 := by simpa [promotes,side,white,back] using promoted
        simp only [unitCost,file,if_true,ne_eq,not_true_eq_false,if_false,bornKind,
          promoted,newkind,no.1]
        exact promotion_stop all.2.1 rank goal
      · simp [bornKind,promoted]
  · have same := (pre_kind ok typed).resolve_left pawnNow
    have old := officer_unit pawnNow same
    have hop := officer_triangle (ordinary_step ok side pawnNow normal) target
    have noPromo : promotes p.turn k m.dst=false := by simp [promotes,pawnNow]
    simp only [bornKind,noPromo,Bool.false_eq_true,if_false,old]
    exact ⟨hop,Nat.le_refl _⟩

#print axioms cost_step
end Chess.Cpp
