import Stalemate.Bitboard.Refinement.WordWalk
import Stalemate.Bitboard.Engine.StreamProof

/-! Compare two streamed traversals even if one has narrower masks.
    The hypotheses are local requirements on callbacks at a *single* move.
    A discarded source or destination must cause the original callback to
    do nothing. No hypothesis concerns an ordered list of generated moves. -/
namespace BitSearch.Fast
set_option maxHeartbeats 450000
set_option maxRecDepth 12000

def guardedFold (f : Nat → Acc → Acc) (x : U) (z : Acc) : Acc :=
  walk (fun j => live (f j)) 64 x z

theorem fold_restrict (f g : Nat → Acc → Acc) (x y : U) (z : Acc)
    (h : ∀ j, j<64 → ∀ s : Acc, s.status=0 →
      (if bit x j then f j s else s) = (if bit y j then g j s else s)) :
    guardedFold f x z = guardedFold g y z := by
  simp only [guardedFold,walk_list,List.foldl_filter]
  have go (l : List Nat) (hl : ∀ j ∈ l, j<64) (a : Acc) :
      l.foldl (fun s j => if bit x j then live (f j) s else s) a =
      l.foldl (fun s j => if bit y j then live (g j) s else s) a := by
    induction l generalizing a with
    | nil => rfl
    | cons j js ih =>
      rw [List.foldl_cons,List.foldl_cons,ih (fun i hi => hl _ (List.mem_cons_of_mem _ hi))]
      by_cases ok : a.status=0
      · simp only [live,ok,bne,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,if_false,
          h j (hl j (by simp)) a ok]
      · simp [live,ok]
  exact go _ (fun _ hj => List.mem_range.mp hj) z

def aim (fn : VisitMove) (b : Board) (g : Geo) (occ : U) (i k a t : Nat) (s : Acc) :=
  if g.between[a*64+t]! &&& occ != 0 then s else callTarget fn b i k a t s

def fireAt (fn : VisitMove) (b : Board) (g : Geo) (c : Nat)
    (occ take allowed : U) (a : Nat) :=
  fire fn b g c occ take allowed a (b.who a) (b.kind (b.who a))

theorem targets_walk (fn : VisitMove) (b : Board) (g : Geo) (occ : U)
    (i k a fuel : Nat) (x : U) (s : Acc) :
    live (targets fn b g occ i k a fuel x) s =
    walk (fun j => live (aim fn b g occ i k a j)) fuel x s := by
  induction fuel generalizing x s with
  | zero => rw [walk_zero,live,targets]; split <;> rfl
  | succ n ih =>
    rw [walk_succ]
    by_cases z : (x==0)=true
    · rw [if_pos z,live,targets,if_pos z]; split <;> rfl
    rw [if_neg z,←ih]
    by_cases halt : s.status=0
    · simp only [live,halt,bne,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,if_false]
      rw [targets,if_neg z]
      simp only [aim,callTarget,byte_eq,Board.who]
      by_cases b0 : (g.between[a*64+lsb x]! &&& occ != 0)=true
      · simp [b0,halt]
      · simp only [if_neg b0]; rfl
    · simp [live,halt]

private theorem unifyFire (fn : VisitMove) (b : Board) (g : Geo) (c : Nat)
    (occ take allowed : U) (a : Nat) :
    fire fn b g c occ take allowed a (b.idx.get! a).toNat (b.idx.get! (96+(b.idx.get! a).toNat)).toNat =
    fireAt fn b g c occ take allowed a := by
  simp only [fireAt,byte_eq,Board.who,Board.kind]
theorem sources_walk (fn : VisitMove) (b : Board) (g : Geo) (c : Nat)
    (occ take allowed : U) (fuel : Nat) (x : U) (s : Acc) :
    live (sources fn b g c occ take allowed fuel x) s =
    walk (fun j => live (fireAt fn b g c occ take allowed j)) fuel x s := by
  induction fuel generalizing x s with
  | zero => rw [walk_zero,live,sources]; split <;> rfl
  | succ n ih =>
    rw [walk_succ]
    by_cases z : (x==0)=true
    · rw [if_pos z,live,sources,if_pos z]; split <;> rfl
    rw [if_neg z,←ih,live_twice]
    unfold live
    split
    · rfl
    · rw [fire_step _ _ _ _ _ _ _ _ _ _ z]
      rw [unifyFire]
      rfl

/-- Short-circuit order of promotions is preserved through selection. -/
theorem promote_compare (f g : VisitMove) (i k a t cap : Nat) (s : Acc)
    (keep : Bool) (ok : s.status=0)
    (h : ∀ p, p ∈ [3,0,2,1] → ∀ z : Acc, z.status=0 →
      (if keep then f i k a t cap p 32 z else z) = g i k a t cap p 32 z) :
    (if keep then promotions f i k a t cap s else s) = promotions g i k a t cap s := by
  have h3 := h 3 (by decide) s ok
  have h0 := h 0 (by decide)
  have h2 := h 2 (by decide)
  have h1 := h 1 (by decide)
  cases keep
  · simp only [if_false, Bool.false_eq_true] at h3 h0 h2 h1
    simp [promotions,←h3,←h0 s ok,←h2 s ok,←h1 s ok,ok]
  · simp only [if_true] at h3 h0 h2 h1
    simp only [promotions,if_true,h3]
    split
    · rfl
    rename_i z3
    simp at z3
    rw [h0 _ z3]
    split
    · rfl
    rename_i z0
    simp at z0
    rw [h2 _ z0]
    split
    · rfl
    rename_i z2
    simp at z2
    exact h1 _ z2

