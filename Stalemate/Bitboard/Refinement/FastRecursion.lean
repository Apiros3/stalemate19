import Stalemate.Bitboard.Refinement.CallbackEq
namespace BitSearch.Fast
open BitSearch.Correct
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000

theorem halted (fn : Callback) (l : List Move) (s : Acc) (hs : s.status≠0) :
    l.foldl (fun z m => live (fn m) z) s = s := by
  induction l with
  | nil => rfl
  | cons m l ih => rw [List.foldl_cons,live,if_pos (by simp [hs]),ih]

theorem visit_eq (lower : Worker) (opt : Run) (x : Frame) (ex sp : Nat) (l : List Move)
    (s : Acc) (hs : s.status=0) :
    l.foldl (fun z m => live (original lower opt x ex sp m) z) s =
    Correct.visit lower (l.filterMap (attempt opt x ex sp)) s := by
  induction l generalizing s with
  | nil => rfl
  | cons m l ih =>
    have eval : original lower opt x ex sp m s =
        (attempt opt x ex sp m).elim s (fun y => y.apply lower s) :=
      (choose_natural opt x ex sp m none some
        (fun z => z.elim s (fun y => y.apply lower s))).symm
    rw [List.foldl_cons,live,if_neg (by simp [hs]),eval,List.filterMap_cons]
    cases attempt opt x ex sp m with
    | none => exact ih _ hs
    | some y =>
      change l.foldl _ (y.apply lower s) =
        Correct.visit lower (y::l.filterMap (attempt opt x ex sp)) s
      rw [Correct.visit]
      by_cases good : (y.apply lower s).status=0
      · rw [if_neg (by simp [good])]; exact ih _ good
      · rw [if_pos (by simp [good])]; exact halted (original lower opt x ex sp) l _ good

def descend (opt : Run) (x : Frame) (fuel : Nat) : Recurse :=
  fun b p dom slack => go opt fuel b (1-x.c) (x.w-(1-x.c)) (x.a-x.c) (x.depth+1) p dom slack

def fastBranch (fn : Recurse) (opt : Run) (x : Frame) : Continuation :=
  fun ex sp src dst s => stream (optimized fn opt x ex sp) x.b opt.r.g x.c src dst s
def slowBranch (lower : Worker) (opt : Run) (x : Frame) : Continuation :=
  fun ex sp src dst s => Correct.visit lower (children opt x ex sp src dst) s

theorem branch_eq {fn : Recurse} {lower : Worker} {opt : Run} {x : Frame}
    (hc : x.c=0 ∨ x.c=1) (hr : RowMask opt.r) (inv : BoardFields opt.r x.b x.c)
    (ih : ∀ ex sp, Along fn lower opt x ex sp) :
    adjust opt.r x.b x.c x.pending (fastBranch fn opt x) (slowBranch lower opt x) := by
  intro ex sp src dst s hs
  unfold fastBranch slowBranch
  rw [stream_restrict _ _ _ _ _ _ _ _ _ (regular_compare hc hr inv (ih ex sp) src dst)
    (castle_compare hc hr inv (ih ex sp) src dst) _ hs,←stream_order _ _ _ _ _ _ _ hc hs]
  exact visit_eq lower opt x ex sp _ s hs

def runFrame (opt : Run) (fuel : Nat) (x : Frame) (s : Acc) :=
  go opt fuel x.b x.c x.w x.a x.depth x.pending x.dom x.slack
    (need opt.r x.b x.pending) (victimsAt opt.r x.b) (forcedAt opt.r x.b) s

theorem init_eq (opt : Run) (x : Frame) (s : Acc) :
    runFrame opt 0 x s =
    newHead opt x.b x.c x.w x.a x.depth x.pending x.dom x.slack
      (need opt.r x.b x.pending) (victimsAt opt.r x.b) (forcedAt opt.r x.b) s
      (fun _ _ _ _ z => z) := by
  rfl

theorem runFrame_eq (opt : Run) (fuel : Nat) (x : Frame) (s : Acc) :
    runFrame opt (fuel+1) x s =
    newHead opt x.b x.c x.w x.a x.depth x.pending x.dom x.slack
      (need opt.r x.b x.pending) (victimsAt opt.r x.b) (forcedAt opt.r x.b) s
      (fastBranch (descend opt x fuel) opt x) := by
  rfl

theorem recurse (opt : Run) (start : Frame)
    (hr : RowMask opt.r)
    (valid : ∀ y, Reached opt start y → BoardFields opt.r y.b y.c)
    (fuel : Nat) (x : Frame) (hx : Reached opt start x)
    (hc : x.c=0 ∨ x.c=1) (s : Acc) (hs : s.status=0) :
    runFrame opt fuel x s = x.apply (BitSearch.go opt fuel) s := by
  induction fuel generalizing x s with
  | zero =>
    rw [init_eq,Frame.apply,go_zero]
    exact newHead_eq _ _ _ _ _ _ _ _ _ _ _ _ hc hs (by unfold adjust;intros;rfl) hr.bound
  | succ fuel ih =>
    have stable : ∀ ex sp, Along (descend opt x fuel) (BitSearch.go opt fuel) opt x ex sp := by
      intro ex sp m hm y hy z hz
      obtain ⟨c,w,a,d⟩ := turn_next hy
      have rec := ih y (.next hx hm hy) (by omega) z hz
      rw [←rec]
      unfold runFrame
      rw [c,w,a,d]
      rfl
    rw [runFrame_eq,unfold_go]
    exact newHead_eq _ _ _ _ _ _ _ _ _ _ _ _ hc hs
      (branch_eq hc hr (valid _ hx) stable) hr.bound

#print axioms recurse
end BitSearch.Fast
