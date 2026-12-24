import Stalemate.Bitboard.Traversal.BitMove

/-! A short-circuit visit to an explicit list of child frames. This
    reduction imposes no conditions on the chess position or prices. -/
namespace BitSearch.Correct
set_option maxHeartbeats 500000

def attempt (opt : Run) (x : Frame) (ex sp : Nat) (m : Move) :=
  choose opt x ex sp m none some

def children (opt : Run) (x : Frame) (ex sp : Nat) (src dst : U) :=
  (x.b.gen opt.r.g x.c src dst).toList.filterMap (attempt opt x ex sp)

def visit (lower : Worker) : List Frame → Acc → Acc
  | [], a => a
  | x::xs, a =>
    let r := x.apply lower a
    if r.status != 0 then r else visit lower xs r

theorem body_eq (opt : Run) (x : Frame) (ex sp : Nat) (lower : Worker)
    (m : Move) (out : Exit) :
    body opt x ex sp lower m out =
    (match attempt opt x ex sp m with
     | none => .yield ⟨none,out.snd⟩
     | some y => advance (y.apply lower out.snd) : ForInStep Exit) := by
  exact (choose_natural opt x ex sp m none some (fun z => match z with
     | none => ForInStep.yield (⟨none,out.snd⟩ : Exit)
     | some y => advance (y.apply lower out.snd))).symm

theorem scan_eq (opt : Run) (x : Frame) (ex sp : Nat) (lower : Worker)
    (xs : List Move) (acc : Acc) :
    result (forIn (m:=Id) xs ⟨none,acc⟩ (body opt x ex sp lower)) =
      visit lower (xs.filterMap (attempt opt x ex sp)) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons m ms ih =>
    rw [List.forIn_cons,body_eq,List.filterMap_cons]
    cases attempt opt x ex sp m with
    | none => exact ih _
    | some y =>
      have k := ih (y.apply lower acc)
      by_cases halt : ((y.apply lower acc).status != 0)=true
      · simp only [advance,halt,if_true,Id.bind_eq,Id.pure_eq,visit,result]
      · simp only [advance,if_neg halt,Id.bind_eq,Id.pure_eq,visit]
        exact k

theorem expand_visit (opt : Run) (x : Frame) (lower : Worker) (ex sp : Nat)
    (src dst : U) (acc : Acc) :
    expand opt x.b x.c x.w x.a x.depth x.pending x.dom x.slack lower ex sp src dst acc =
    visit lower (children opt x ex sp src dst) acc := by
  rw [expand_eq,←Array.forIn_toList]
  exact scan_eq opt x ex sp lower _ _

def check (opt : Run) (x : Frame) (acc : Acc) (act : Continuation) :=
  headCheck opt x.b x.c x.w x.a x.depth x.pending x.dom x.slack acc act

theorem unfold_go (opt : Run) (f : Nat) (x : Frame) (acc : Acc) :
    x.apply (go opt (f+1)) acc =
      check opt x acc (fun ex sp src dst a =>
        visit (go opt f) (children opt x ex sp src dst) a) := by
  unfold Frame.apply check
  rw [go_succ]
  apply congrArg (headCheck opt x.b x.c x.w x.a x.depth x.pending x.dom x.slack acc)
  funext ex sp src dst a
  exact expand_visit opt x _ ex sp src dst a

#print axioms unfold_go
end BitSearch.Correct
