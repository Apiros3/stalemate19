import Stalemate.Search.Reference.SearchTravel
namespace Chess.Cpp
open Ledger Kind

/-- At the end every required identity must occupy precisely its specified
    square, with its actual final type. Extra men do not help the estimate. -/
def EndsAt (tg : Targets) (q : Pos) (out : Labels) : Prop :=
  ∀ a ∈ origins, ∀ goal, tg a = some goal →
    findWhite q out a = some (goal.square,goal.kind)

def earlier (p : Pos) (k : Kind) (m : Move) (tail : Option Bool) : Option Bool :=
  if p.turn=white ∧ isCastle k m=true then some (short m) else tail

/-- Trace with a tag for the white castle still to be played. -/
inductive Plans : Option Bool → Pos → Labels → List Move → Pos → Labels → Prop where
  | nil {p : Pos} {l : Labels} : Plans none p l [] p l
  | cons {p q : Pos} {l out : Labels} {m : Move} {ms : List Move} {k : Kind}
      {rem : Option Bool} (ok : allowed p k m=true)
      (tail : Plans rem (after p k m) (record 5 p l k m) ms q out) :
      Plans (earlier p k m rem) p l (m::ms) q out

variable {p q : Pos} {k : Kind} {m : Move} {ms : List Move} {l out : Labels}
  {s origin : Sq} {pending : Option Bool}

theorem plans_of_trace (tr : Trace 5 p l ms q out) :
    ∃ pend, Plans pend p l ms q out := by
  induction tr with
  | nil => exact ⟨_,.nil⟩
  | cons ok _ ih =>
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.cons ok tail⟩

theorem Plans.trace (h : Plans pending p l ms q out) : Trace 5 p l ms q out := by
  induction h with
  | nil => exact .nil
  | cons ok _ ih => exact .cons ok ih

theorem Plans.permitted (h : Plans pending p l ms q out) :
    possibleCastle p pending=true := by
  induction h with
  | nil => rfl
  | @cons p q l out m ms k rem ok tail ih =>
    unfold earlier
    split
    · next yes =>
      have right := castle_right ok yes.2
      rw [yes.1] at right; exact right
    · cases rem with
      | none => rfl
      | some sh =>
        simp only [possibleCastle,after,Bool.and_eq_true] at ih
        exact ih.1

theorem castle_last (ok : allowed p k m=true)
    (side : p.turn=white) (cs : isCastle k m=true)
    (right : possibleCastle (after p k m) pending=true) : pending=none := by
  cases pending with
  | none => rfl
  | some sh =>
    simp [possibleCastle,after,side,(castle_info ok cs).1] at right

theorem findWhite_info (h : findWhite p l origin = some (s,k)) :
    s ∈ squares ∧ p.board s = some (white,k) ∧ (l s).origin=origin := by
  unfold findWhite at h
  cases f : squares.find? (fun t => decide ((l t).origin=origin ∧
      (p.board t).map Prod.fst = some white)) with
  | none => rw [f] at h; contradiction
  | some t =>
    have mem := List.mem_of_find?_eq_some f
    have fs := List.find?_some f
    have good := of_decide_eq_true fs
    cases e : p.board t with
    | none => simp [e] at good
    | some u =>
      obtain ⟨c,z⟩ := u
      have cw : c=white := by simpa [e] using good.2
      rw [f] at h
      simp [e] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [cw] at e
      exact ⟨mem,e,good.1⟩

theorem findWhite_exact (g : Valid 5 p.board l) (hs : s ∈ squares)
    (occ : p.board s = some (white,k)) :
    findWhite p l (l s).origin = some (s,k) := by
  unfold findWhite
  cases f : squares.find? (fun t => decide ((l t).origin=(l s).origin ∧
      (p.board t).map Prod.fst = some white)) with
  | none =>
    have fail := List.find?_eq_none.mp f s hs
    simp [occ] at fail
  | some t =>
    have fs := List.find?_some f
    have good := of_decide_eq_true fs
    cases e : p.board t with
    | none => simp [e] at good
    | some u =>
      have same := g.distinct _ _ _ _ e occ good.1
      subst t
      simp [occ]

theorem findWhite_iff (g : Valid 5 p.board l) :
    findWhite p l origin = some (s,k) ↔
      s ∈ squares ∧ p.board s = some (white,k) ∧ (l s).origin=origin := by
  refine ⟨findWhite_info,?_⟩
  rintro ⟨hs,occ,rfl⟩
  exact findWhite_exact g hs occ

def Alive (tg : Targets) (p : Pos) (l : Labels) : Prop :=
  ∀ a ∈ origins, ∀ goal, tg a=some goal →
    ∃ s k, findWhite p l a=some (s,k) ∧ (k=pawn ∨ k=goal.kind)

theorem EndsAt.alive {tg : Targets} (done : EndsAt tg p l) : Alive tg p l := by
  intro a ha t req
  exact ⟨_,_,done a ha _ req,.inr rfl⟩

#print axioms plans_of_trace
#print axioms Plans.permitted
#print axioms findWhite_iff
end Chess.Cpp
