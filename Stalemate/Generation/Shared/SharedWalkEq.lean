import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Shared.SharedWalk
import Stalemate.Generation.Traversal.TraversalGuideEq

namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open BitSearch.Fast Victim.Exec Sprint
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace Rush
theorem offer_eq (cont : Frame → Bool) (f : Frame) (cs : Option Bool) (k i : Sq)
    (a : Int) (v : Card cs k i) :
    offer cont f cs k i a v=
      if (BitSearch.pop (v.val.required f):Int) ≤ min ((f.x.s.w:Int)-v.val.toll) (a-1)
      then cont (f.place cs k i v.val.t) else true := by
  simp only [offer,move_eq]
  split <;> split <;> first | rfl | arith

theorem cards_eq {α : Type} (p : α → Prop) (f : ∀ a, p a → Bool) (g : α → Bool)
    (same : ∀ a h, f a h=g a) (xs : List α) (ok : ∀ a∈xs,p a) :
    cards p f xs ok = every g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [cards,every,same,ih]

theorem route_eq (cont : Frame → Bool) (f : Frame) (cs : Option Bool) (k i : Sq)
    (limit : Int) : Rush.route cont f cs k i f.x.s.a limit = Sprint.route cont f cs k i limit := by
  unfold Rush.route Sprint.route
  apply cards_eq
  intro v hv
  simp only [send,offer_eq]

theorem fixed_eq (cont : Frame → Bool) (f : Frame) (cs : Option Bool) (k t : Sq)
    (limit : Int) : Rush.fixed cont f cs k t f.x.s.a limit =
      every (fun i => single cont f cs k i t limit) f.x.s.act := by
  have hv (i : Sq) : (token cs k i t).val=guide cs k i t := look_eq cs k i t
  simp only [Rush.fixed,single,put,offer_eq,hv,Sprint.guide_req,charge_eq]
  rfl

private theorem natCheck (a w h d x y z n t : Nat) :
   ((n ≤ a ∧ n ≤ w ∧ h+a < 9+min a w) ∧
    h+a+d+x ≤ 9+w+min x (z+w-n) ∧ t+x+y ≤ 9 + 2*min x (z+w-n)) ↔
    ((n:Int) ≤ min (a:Int) w ∧ (h:Int)+a-min (a:Int) w < 9 ∧
     (h:Int)+a+d+x-w-min (x:Int) (z+w-(n:Int)) ≤ 9 ∧
     (t:Int)+x+y ≤ 9+2*min (x:Int) (z+w-(n:Int))) := by
  have first : (n ≤ a ∧ n ≤ w ∧ h+a < 9+min a w) ↔
    ((n:Int) ≤ min (a:Int) w ∧ (h:Int)+a-min (a:Int) w < 9) := by arith
  rw [←@and_assoc ((n : Int) ≤ min (a:Int) w) _ _,←first]
  apply and_congr_right
  intro hi
  have save : min (x:Int) (z+w-(n:Int)) = (min x (z+w-n) : Nat) := by arith
  rw [save]
  generalize min x (z+w-n)=m
  clear hi first
  arith

theorem pass_eq (f : Frame) (d : Nat) :
    pass f d f.x.s.act.length (BitSearch.pop f.req)=f.check d := by
  apply Bool.eq_iff_iff.mpr
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq,Frame.check,Frame.size,
    Frame.cap,Frame.tax,Frame.save,State.a,State.m]
  exact natCheck _ _ _ _ _ _ _ _ _

theorem leap_eq (cont : Frame → Bool) (f : Frame) (cs : Option Bool) (k : Sq)
    (d : Nat) (ok : f.check d=true) :
    Rush.leap cont f cs k f.x.s.act.length (BitSearch.pop f.req)=Sprint.leap cont f cs k := by
  have lo : 0≤f.slack := by
    simp only [Frame.check,decide_eq_true_eq,State.m] at ok
    have g := ok.2.1
    have j := ok.1
    clear ok
    unfold Frame.slack
    arith
  have limit :
      (min f.x.s.w (f.x.s.w + 1 - max (BitSearch.pop f.req) (f.x.s.h+f.x.s.act.length-9)) : Nat) =
        min (f.x.s.w:Int) (f.slack+1) := by
    clear ok
    simp only [Frame.slack,Frame.size,State.a] at lo ⊢
    arith
  simp only [Rush.leap,Sprint.leap,limit,if_neg (Int.not_lt.mpr lo)]
  have he : (f.x.s.act.length:Int)=f.x.s.a := rfl
  simp only [he,Rush.route_eq,Rush.fixed_eq]
  rfl

theorem visit_eq (cs : Option Bool) (k : Sq) (d : Nat) (onDone : Frame → Bool)
    (fuel : Nat) :
    visit cs k d onDone fuel=sprintSearch cs k d onDone fuel := by
  induction fuel with
  | zero => funext f; rfl
  | succ n ih =>
    funext f
    simp only [visit,sprintSearch,ih,pass_eq]
    by_cases ok : f.check d=true
    · simp only [if_pos ok, Rush.leap_eq _ _ _ _ _ ok]
    · simp only [if_neg ok]
end Rush

theorem rushSearch_eq (cs : Option Bool) (k : Sq) (d : Nat) (onDone : Frame → Bool)
    (fuel : Nat) (f : Frame) :
    rushSearch cs k d onDone fuel f=sprintSearch cs k d onDone fuel f := by
  rw [rushSearch,Rush.visit_eq]
#print axioms rushSearch_eq
end Chess.Generator.Scan.Rapid
