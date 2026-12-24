import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Constructive.Lists
import Stalemate.Bounds.Groups.GroupTrace
namespace Chess.Cpp
open Ledger Groups

theorem bits_perm : bits.Perm squares :=
  List.finite_isPerm_iff.mp (by decide +kernel)

theorem live_mass (p : Pos) (l : Labels) :
    mass 5 .losses p.board l = -((live p).length : Int) := by
  unfold live
  rw [(bits_perm.filter (owns p white)).length_eq]
  unfold mass
  induction squares with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons,List.sum_cons,List.filter_cons,ih]
    cases h : p.board s with
    | none => simp [value,owns,h]
    | some u =>
      rcases u with ⟨c,k⟩
      cases c <;> simp [value,owns,h,white] <;> omega

variable {p q : Pos} {l out : Labels} {ms : List Move}

theorem capture_count (tr : Trace 5 p l ms q out) :
    (live p).length = (hits (events p l ms)).length + (live q).length := by
  induction tr with
  | nil => simp [events,hits]
  | @cons p q l out m ms k ok rest ih =>
    have a := master_change 5 .losses l ok
    simp only [live_mass] at a
    rw [events_cons ok]
    unfold hits at *
    rcases enemy_only ok with h|⟨z,h⟩ <;> cases e : p.turn <;>
      simp [e,arrival,h,white,black,value] at a ⊢ <;> omega

theorem event_count (tr : Trace 5 p l ms q out) (good : Valid 5 p.board l)
    (turn : q.turn=white) : (events p l ms).length=(ms.length+1)/2 := by
  induction tr with
  | nil => rfl
  | @cons p q l out m ms k ok rest ih =>
    have a := (history (.cons ok rest) good turn).2.1
    rw [events_cons ok]
    specialize ih (valid_step good ok) turn
    cases e : p.turn <;> simp [white,black,e,ih] at a ⊢ <;> omega

theorem owed_exact {r : Config} {n : Node} (tr : Trace 5 n.p n.l ms q out)
    (endCount : (live q).length = r.homeSq.length) :
    (hits (events n.p n.l ms)).length = owed r n := by
  unfold owed
  rw [capture_count tr,endCount,Nat.add_sub_cancel]

theorem owed_le {r : Config} {n : Node} (tr : Trace 5 n.p n.l ms q out)
    (good : Valid 5 n.p.board n.l) (turn : q.turn=white)
    (endCount : (live q).length = r.homeSq.length)
    (clock : (ms.length+1)/2 ≤ n.a) : owed r n ≤ n.a := by
  rw [← owed_exact tr endCount]
  apply Nat.le_trans (List.length_filter_le _ _)
  rwa [event_count tr good turn]

theorem clock_step {n : Node} {m : Move} {k : Kind}
    (ok : allowed n.p k m = true) (rest : Trace 5 (after n.p k m)
      (record 5 n.p n.l k m) ms q out) (good : Valid 5 n.p.board n.l)
    (turn : q.turn=white) (r : Config)
    (w : n.w=(m::ms).length/2) (a : n.a=((m::ms).length+1)/2) :
    timeLeft n=true ∧ (advance r n k m).w=ms.length/2 ∧
      (advance r n k m).a=(ms.length+1)/2 := by
  have par := (history (.cons ok rest) good turn).2.1
  cases h : n.p.turn <;>
    simp [timeLeft,advance,h,white] at par w a ⊢ <;> arith

end Chess.Cpp
