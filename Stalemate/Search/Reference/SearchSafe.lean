import Stalemate.Search.Reference.SearchNeed
namespace Chess.Cpp
open Kind Ledger
variable {tg : Targets} {p q : Pos} {l out : Labels} {k : Kind} {m : Move}
  {ms : List Move} {rem : Option Bool} {pending : Option Bool} {goal : Target} {doomed : Nat}

theorem Plans.advance (h : Plans pending p l (m::ms) q out) (ok : allowed p k m=true) :
    Plans (remaining pending p k m) (after p k m) (record 5 p l k m) ms q out := by
  cases h with
  | @cons _ _ _ _ _ _ z rem valid tail =>
    have same := (moveData valid).2.2.1
    rw [(moveData ok).2.2.1] at same
    have kz : k=z := (Prod.mk.inj (Option.some.inj same)).2
    subst z
    have eq : remaining (earlier p k m rem) p k m=rem := by
      by_cases yes : p.turn=white ∧ isCastle k m=true
      · rw [castle_last ok yes.1 yes.2 tail.permitted]
        simp [remaining,yes.1,yes.2,white]
      · simp only [remaining,Bool.and_eq_true,earlier,white] at *
        simp [yes]
    rw [eq]
    exact tail

private theorem survivor_guards (g : Valid 5 p.board l) (clean : Pristine p l)
    (ok : allowed p k m=true) (side : p.turn=white) (normal : isCastle k m≠true)
    (tail : Plans rem (after p k m) (record 5 p l k m) ms q out) (ends : EndsAt tg q out)
    (turn : q.turn=white) (req : tg (l m.src).origin=some goal) (sp : Nat) :
    let ex := (m::ms).length/2 - need tg p l rem
    sourceOK tg p l rem ex k m=true ∧ stepOK tg p l rem ex sp k m=true := by
  have live := tail.alive (valid_step g ok) ends
  have typed := live.typed g ok side normal req
  have no := not_involved g clean ok side tail.permitted
  have promote : (!promotes p.turn k m.dst || decide (m.promote=goal.kind))=true := by
    by_cases pr : promotes p.turn k m.dst=true
    · simp [promotion_legal ok typed pr]
    · simp [pr]
  have pay := tail.need_le (valid_step g ok) (pristine_step clean ok) ends turn
  have half := half_step g ok tail turn
  rw [if_pos side] at half
  have eq := (survivor g clean ok side normal tail ends req).2
  have delta (zero : surcharge rem (l m.src).origin m.src goal=0) :
      cost tg (l m.src).origin k m.dst + 1 ≤ cost tg (l m.src).origin k m.src +
        ((m::ms).length/2 - need tg p l rem) := by arith
  constructor
  · cases rem with
    | some sh => simp [sourceOK]
    | none =>
      have d := delta (by simp [surcharge,lane])
      simp [sourceOK,side,white,req,-List.length_cons]
      arith
  · simp only [stepOK,if_pos side,if_neg normal,no,Bool.not_false,Bool.true_and,req,promote]
    by_cases skip : rem.isSome=true ∧ m.src=goal.square
    · simp [skip.1,skip.2]
    · have zero : surcharge rem (l m.src).origin m.src goal=0 := by
        cases rem with
        | none => simp [surcharge,lane]
        | some sh =>
          have ne : m.src≠goal.square := by intro h; exact skip ⟨rfl,h⟩
          simp [surcharge,ne]
      simp [delta zero,-List.length_cons]

private theorem step_guards (g : Valid 5 p.board l) (clean : Pristine p l)
    (ok : allowed p k m=true)
    (tail : Plans rem (after p k m) (record 5 p l k m) ms q out) (ends : EndsAt tg q out)
    (turn : q.turn=white) (room : sumConsumes tg p l (m::ms) ≤ doomed) :
    let pend := earlier p k m rem
    let ex := (m::ms).length/2 - need tg p l pend
    sourceOK tg p l pend ex k m=true ∧ stepOK tg p l pend ex (min ex doomed) k m=true := by
  by_cases side : p.turn=white
  · by_cases cs : isCastle k m=true
    · simp [sourceOK,stepOK,earlier,side,cs,white]
    · have un : earlier p k m rem=rem := by simp [earlier,cs]
      simp only [un]
      cases req : tg (l m.src).origin with
      | some goal => exact survivor_guards g clean ok side cs tail ends turn req _
      | none =>
        have spare := (Plans.cons ok tail).need_spare g clean ends turn
        have one : consumes tg p l k m=1 := by simp [consumes,side,white,cs,req]
        rw [sumConsumes_cons _ _ _ ok,one] at room spare
        rw [un] at spare
        have no := not_involved g clean ok side tail.permitted
        simp [sourceOK,stepOK,side,white,cs,req,no,-List.length_cons]
        arith
  · have blackTurn : p.turn=black := Bool.eq_false_iff.mpr side
    have live := tail.alive (valid_step g ok) ends
    have hit := live.victim_ok g ok blackTurn
    simp only [sourceOK,stepOK,blackTurn,black,Bool.not_false,Bool.true_or,
      Bool.false_eq_true,if_false,hit,and_self]

theorem Plans.guards (h : Plans pending p l (m::ms) q out) (ok : allowed p k m=true)
    (g : Valid 5 p.board l) (clean : Pristine p l) (ends : EndsAt tg q out)
    (turn : q.turn=white) (room : sumConsumes tg p l (m::ms) ≤ doomed) :
    let ex := (m::ms).length/2 - need tg p l pending
    sourceOK tg p l pending ex k m=true ∧
      stepOK tg p l pending ex (min ex doomed) k m=true := by
  cases h with
  | @cons _ _ _ _ _ _ z rem valid tail =>
    have same := (moveData valid).2.2.1
    rw [(moveData ok).2.2.1] at same
    have kz : k=z := (Prod.mk.inj (Option.some.inj same)).2
    subst z
    exact step_guards g clean ok tail ends turn room

#print axioms Plans.advance
#print axioms Plans.guards
end Chess.Cpp
