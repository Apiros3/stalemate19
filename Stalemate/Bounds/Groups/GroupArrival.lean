import Stalemate.Bounds.Groups.GroupTrace
import Stalemate.Bounds.Travel.Lost
namespace Chess.Groups
open Kind Ledger Cpp

variable {p q : Pos} {k : Kind} {m : Move} {l out : Labels} {ms : List Move}
  {s : Sq} {i : Sq} {b : Arrival} {pending : Option Bool}

theorem fullLength (tr : Trace 5 p l ms q out) (valid : Valid 5 p.board l) (turn : q.turn=white) :
    (events p l ms).length=(ms.length+1)/2 := by
  induction tr with
  | nil => rfl
  | @cons p q l out m ms k ok tail ih =>
    have parity := (history tail (valid_step valid ok) turn).2.1
    change ((!p.turn)=white ↔ ms.length%2=0) at parity
    rw [events_cons ok]
    have recStep := ih (valid_step valid ok) turn
    cases side : p.turn <;>
      simp [black,side,white] at parity ⊢ <;> omega

theorem event_mem (ok : allowed p k m=true)
    (h : b ∈ events p l (m::ms)) :
    (p.turn=black ∧ b=arrival p l k m) ∨
    b ∈ events (after p k m) (record 5 p l k m) ms := by
  rw [events_cons ok] at h
  dsimp only at h
  split at h
  · next side =>
    exact (List.mem_cons.mp h).elim (fun eq => .inl ⟨side,eq⟩) Or.inr
  · exact .inr h

theorem event_head (ok : allowed p k m=true) (side : p.turn=black) (l : Labels) (ms : List Move) :
    arrival p l k m ∈ events p l (m::ms) := by
  rw [events_cons ok]
  simp [side]

theorem fixed_origin {ty : Option Kind} (ok : allowed p k m=true)
    (endpt : fixed (after p k m) ty s=true) :
    fixed p ty s=true ∨ p.turn=black ∧ s=m.dst ∨
      isCastle k m=true ∧ p.turn=black ∧ s=transit p.turn (short m) ∧ ty≠some bishop := by
  cases e : (after p k m).board s with
  | none => simp [fixed,e] at endpt
  | some u =>
    obtain ⟨side,z⟩ := u
    simp only [fixed,e,Option.any_some,Bool.and_eq_true,beq_iff_eq] at endpt
    obtain ⟨rfl,accepted⟩ := endpt
    rcases occupied_record (roof:=5) (l:=birth) ok e with
      ⟨old,_,_,_⟩|⟨eq,me,_⟩|⟨castle,eq,me,_⟩
    · left; simpa [fixed,old] using accepted
    · exact .inr (.inl ⟨(Prod.mk.inj me).1.symm,eq⟩)
    · refine .inr (.inr ⟨castle,(Prod.mk.inj me).1.symm,eq,?_⟩)
      intro h; rw [h,(Prod.mk.inj me).2] at accepted
      contradiction

theorem standing_origin {ty : Option Kind} (ok : allowed p k m=true)
    (endpt : standing (after p k m) ty s=true) :
    standing p ty s=true ∨ p.turn=black ∧ s=m.dst := by
  simp only [standing,Bool.or_eq_true,Bool.and_eq_true,rookCredit,bne_iff_ne] at endpt ⊢
  rcases endpt with actual|⟨eligible,right,square⟩
  · rcases fixed_origin ok actual with prior|step|⟨cs,side,loc,ne⟩
    · exact .inl (.inl prior)
    · exact .inr step
    · have r := castle_right ok cs
      rw [side] at r loc
      left; right
      refine ⟨ne,?_,?_⟩
      · cases sh : short m <;> rw [sh] at r
        · exact Or.inl r
        · exact Or.inr r
      · cases sh : short m <;> rw [sh] at loc
        · exact .inl (decide_eq_true loc)
        · exact .inr (decide_eq_true loc)
  · left; right
    exact ⟨eligible,right.imp (fun h => (Bool.and_eq_true_iff.mp h).1)
      (fun h => (Bool.and_eq_true_iff.mp h).1),square⟩

theorem must_arrive {ty : Option Kind} (tr : Trace 5 p l ms q out)
    (endpt : standing q ty s=true) (absent : standing p ty s=false) :
    ∃ b ∈ events p l ms, b.dst=s := by
  induction tr with
  | nil => rw [absent] at endpt; contradiction
  | @cons p q l out m ms k ok tail ih =>
    cases present : standing (after p k m) ty s with
    | false =>
      obtain ⟨b,hb,d⟩ := ih endpt present
      refine ⟨b,?_,d⟩
      rw [events_cons ok]
      dsimp only
      split
      · exact List.mem_cons_of_mem _ hb
      · exact hb
    | true =>
      have step := (standing_origin ok present).resolve_left (by rw [absent]; decide)
      exact ⟨_,event_head ok step.1 l ms,step.2.symm⟩

theorem covered_groups {gs : List Group} (tr : Trace 5 p l ms q out) (endpt : Finished q gs) :
    covers (events p l ms) (unmet p gs) := by
  intro g hg
  obtain ⟨mem,none⟩ := List.mem_filter.mp hg
  obtain ⟨s,hs,fixed⟩ := endpt g mem
  have clear : standing p g.kind s=false := by
    simp only [Bool.not_eq_true',List.any_eq_false] at none
    exact Bool.eq_false_iff.mpr (none s hs)
  obtain ⟨b,hb,rfl⟩ := must_arrive tr (Bool.or_eq_true_iff.mpr (.inl fixed)) clear
  exact ⟨b,hb,hs⟩

theorem covered_blocks {block : List Sq} (tr : Trace 5 p l ms q out) (endpt : BlocksAt q block) :
    ∀ s ∈ required p block, ∃ b ∈ events p l ms, b.dst=s := by
  intro s h
  obtain ⟨mem,absent⟩ := List.mem_filter.mp h
  obtain ⟨z,occ⟩ := endpt s mem
  exact must_arrive (ty:=none) tr (by simp [standing,fixed,occ])
    (by simpa only [Bool.not_eq_true'] using absent)

theorem taken_now (ok : allowed p k m=true) (side : p.turn=black)
    (hit : (arrival p l k m).hit.isSome=true) :
    owns p white m.dst=true ∨ p.ep=some m.dst := by
  by_cases ep : takeEP p k m=true
  · exact .inr (of_decide_eq_true ep).2.1
  rcases enemy_only ok with no|⟨z,h⟩
  · simp [arrival,no] at hit
  · simp only [victim,if_neg ep,side] at h
    left; simp [owns,h,black,white]

#print axioms covered_groups
#print axioms covered_blocks
end Chess.Groups
