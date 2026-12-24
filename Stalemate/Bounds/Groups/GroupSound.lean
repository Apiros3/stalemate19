import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Groups.GroupPayment
import Stalemate.Search.Reference.SearchNeed
namespace Chess.Groups
open Kind Ledger Cpp

variable {p q : Pos} {k z : Kind} {m : Move} {l out : Labels} {ms : List Move}
  {s i t : Sq} {b : Arrival} {tg : Targets} {pending : Option Bool} {d sp : Nat}
  {n : Node} {r : Config} {pins : List Sq}

/-- Each billed move contributes exactly one entry in the list of
    ordinary moves by missing White identities. -/
theorem spends_eq (tr : Trace 5 p l ms q out) (tg : Targets) :
    (spenders tg p l ms).length=sumConsumes tg p l ms := by
  induction tr with
  | nil => rfl
  | @cons p q l out m ms k ok tail ih =>
    rw [sumConsumes_cons _ _ _ ok,spenders,mover ok]
    have e : consumes tg p l k m=0 ∨ consumes tg p l k m=1 := by
      unfold consumes; split <;> simp
    rcases e with e|e <;> simp [e,ih,Nat.add_comm]

/-- If a pawn promotes and *then* moves, even the initial double step
    cannot get it to the new landing square with fewer than seven minus
    the current rank moves. A capture on the promotion square itself
    is handled by the ordinary pawn distance. -/
theorem pawn_extra {u : Sq} (rank : u.2=7) (advance : distance pawn s u < d) :
    7 ≤ d+s.2 := by
  simp only [distance,pawnTravel,rank] at advance
  split at advance
  · arith
  · split at advance <;> arith

theorem Access.can_reach (h : Access n.pending n.p i s t z d)
    (occ : n.p.board s=some (white,z)) (id : (n.l s).origin=i)
    (lost : s ∈ missingLive tg n.p n.l) (small : d≤sp) :
    canReach n (missingLive tg n.p n.l) sp t=true := by
  refine List.any_eq_true.mpr ⟨s,lost,?_⟩
  have kind : asKind n.p s=z := by simp [asKind,occ]
  simp only [kind,id,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  cases h with
  | direct dist => exact .inl (.inl (Nat.le_trans dist small))
  | promoted pawn a _ rank advance =>
    exact .inl (.inr ⟨pawn,.inl (.inl (Nat.le_trans (pawn_extra rank advance) (Nat.add_le_add_right small _)))⟩)
  | currentEP pawn rank loc _ ep =>
    exact .inl (.inr ⟨pawn,.inl (.inr ⟨by rw [loc,rank],ep⟩)⟩)
  | laterEP pawn pay rank loc => exact .inl (.inr ⟨pawn,.inr ⟨by arith,rank,loc⟩⟩)
  | castle sh plan eq _ => right; simp [plan,eq]

theorem can_reach (plan : Plans n.pending n.p n.l ms q out)
    (g : Valid 5 n.p.board n.l) (clean : Pristine n.p n.l)
    (ends : EndsAt tg q out) (kingLive : tg (4,0) ≠ none)
    (budget : sumConsumes tg n.p n.l ms ≤ sp) :
    reaches (canReach n (missingLive tg n.p n.l) sp) (events n.p n.l ms) := by
  intro b mem taken
  cases e : b.hit with
  | none => rw [e] at taken; contradiction
  | some id =>
    obtain ⟨absent,_,s,z,hs,occ,origin,path⟩ := access plan g clean ends kingLive mem e
    have sub : (spenders tg n.p n.l ms).length ≤ sp :=
      Nat.le_trans (Nat.le_of_eq (spends_eq plan.trace tg)) budget
    rw [←origin] at absent
    exact path.can_reach occ origin (inMissing hs occ absent) (Nat.le_trans List.count_le_length sub)

theorem mask_sound (plan : Plans n.pending n.p n.l ms q out)
    (g : Valid 5 n.p.board n.l) (clean : Pristine n.p n.l)
    (ends : EndsAt r.tg q out) (turn : q.turn=white) (kingLive : r.tg (4,0) ≠ none)
    (nb : r.block.Nodup) (cfg : r.groups=fromMasks (q.royal white) r.homeSq r.block pins)
    (np : pins.Nodup) (friendly : pins ⊆ r.homeSq) (homes : HomeAt q r.homeSq)
    (blocks : BlocksAt q r.block) (pinned : PinsAt q pins)
    (clock : (ms.length+1)/2 ≤ n.a) (taken : (hits (events n.p n.l ms)).length = owed r n)
    (budget : sumConsumes r.tg n.p n.l ms ≤ sp) :
    (masks r n (owed r n) sp).pass n.a (owed r n) sp=true ∧
    ∀ m, ms.head?=some m → (masks r n (owed r n) sp).dst n.p n.a sp m.dst=true := by
  have account : Accounting n.p r.block r.groups (initialLost r.tg n.p n.l n.pending)
      (canReach n (missingLive r.tg n.p n.l) sp) n.a (owed r n) sp (events n.p n.l ms) := by
    refine ⟨nb,?_,covered_blocks plan.trace blocks,?_,?_,taken,?_,can_reach plan g clean ends kingLive budget⟩
    · rw [cfg]; exact groups_apart nb np friendly
    · rw [cfg]; exact covered_groups plan.trace (finished turn homes blocks pinned)
    · rwa [fullLength plan.trace g turn]
    · exact Nat.le_trans (bounded plan g clean ends kingLive)
        (Nat.le_trans (Nat.le_of_eq (spends_eq plan.trace r.tg)) budget)
  refine ⟨account.pass,?_⟩
  intro m head
  by_cases side : n.p.turn=black
  · have run := plan.trace
    cases ms with
    | nil => contradiction
    | cons first rest =>
      obtain rfl := Option.some.inj head
      have ok : ∃ k, allowed n.p k first=true := by cases run with | cons ok _ => exact ⟨_,ok⟩
      obtain ⟨k,ok⟩ := ok
      exact account.dst (event_head ok side n.l rest) (taken_now ok side)
  · have c : n.p.turn=white := by cases e : n.p.turn <;> simp [e,white,black] at side ⊢
    simp [Tests.dst,c]

#print axioms can_reach
#print axioms mask_sound
end Chess.Groups
