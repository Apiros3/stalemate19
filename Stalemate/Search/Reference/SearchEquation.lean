import Stalemate.Search.Reference.SearchStable
namespace Chess.Cpp
open Kind Ledger
variable {tg : Targets} {p q : Pos} {l out : Labels} {k : Kind} {m : Move}
  {ms : List Move} {rem : Option Bool} {s a : Sq} {goal : Target}

private theorem sum_replace {f g : Sq → Nat} {xs : List Sq}
    (nd : xs.Nodup) (mem : a ∈ xs) (eq : ∀ b∈xs, b≠a → f b=g b) :
    (xs.map f).sum + g a = (xs.map g).sum + f a := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨n,rest⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with same|later
    · subst x
      have maps : xs.map f=xs.map g := by
        apply List.map_congr_left
        intro b hb
        apply eq b (List.mem_cons_of_mem _ hb)
        rintro rfl
        contradiction
      rw [maps]
      arith
    · have same := eq x (by simp) (by rintro rfl; contradiction)
      have restEq := ih rest later (fun b hb => eq b (List.mem_cons_of_mem _ hb))
      arith

theorem mover_equation (g : Valid 5 p.board l) (clean : Pristine p l)
    (ok : allowed p k m=true) (side : p.turn=white) (normal : isCastle k m≠true)
    (tail : Plans rem (after p k m) (record 5 p l k m) ms q out) (ends : EndsAt tg q out) :
    let i := (l m.src).origin
    need tg p l rem + contribution tg (after p k m) (record 5 p l k m) rem i =
      need tg (after p k m) (record 5 p l k m) rem + contribution tg p l rem i := by
  have own := (moveData ok).2.2.1
  rw [side] at own
  have un : earlier p k m rem=rem := by simp [earlier,normal]
  have yes := (Plans.cons ok tail).permitted
  rw [un] at yes
  have live := tail.alive (valid_step g ok) ends
  have eq := sum_replace (f:=contribution tg p l rem)
      (g:=contribution tg (after p k m) (record 5 p l k m) rem)
      origins_once (in_origins g own) (by
        intro b hb ne
        have e := stable g clean ok tail.permitted live hb (fun _ _ => ne)
        rw [un] at e
        exact e)
  simp only [need,yes,tail.permitted,if_true,Nat.add_assoc,eq]

private theorem surcharge_step (g : Valid 5 p.board l) (ok : allowed p k m=true)
    (side : p.turn=white) (typed : k=pawn ∨ k=goal.kind)
    (hop : unitCost goal (l m.src).origin k m.src ≤ unitCost goal (l m.src).origin k m.dst+1) :
    let i := (l m.src).origin
    surcharge rem i m.src goal + unitCost goal i k m.src ≤ unitCost goal i k m.dst + 1 := by
  unfold surcharge
  dsimp
  split
  · next hit =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
    have rank : m.src.2=0 := by
      have h := hit.1.2
      rcases rem with _|(_|_) <;> simp [lane] at h <;> exact h.1
    have np : k≠pawn := by
      intro isPawn
      have own := (moveData ok).2.2.1
      rw [side,isPawn] at own
      have high := (journey_pawn_travel (g.path _ _ own)).2.2.1
      arith
    have typ := typed.resolve_left np
    have data := moveData ok
    have ne : distance k m.dst m.src≠0 :=
      fun h => data.2.2.2 ((distance_zero data.2.1 data.1).mp h).symm
    rw [officer_unit np typ,officer_unit np typ,←hit.2,(distance_zero data.1 data.1).mpr rfl]
    arith
  · simpa using hop

/-- Travel slack and the original C++ cost delta for a surviving white mover. -/
theorem survivor (g : Valid 5 p.board l) (clean : Pristine p l)
    (ok : allowed p k m=true) (side : p.turn=white) (normal : isCastle k m≠true)
    (tail : Plans rem (after p k m) (record 5 p l k m) ms q out) (ends : EndsAt tg q out)
    (req : tg (l m.src).origin=some goal) :
    let i := (l m.src).origin
    let now := need tg p l rem
    let next := need tg (after p k m) (record 5 p l k m) rem
    now ≤ next + 1 ∧
      now + cost tg i k m.dst ≤ next + surcharge rem i m.src goal + cost tg i k m.src := by
  have own := (moveData ok).2.2.1
  rw [side] at own
  have live := tail.alive (valid_step g ok) ends
  have typed := live.typed g ok side normal req
  have target := ends.target (in_origins g own) req
  have steps := cost_step ok side normal g target typed
  have charge := surcharge_step (rem:=rem) g ok side (pre_kind ok typed) steps.1
  have eq := mover_equation g clean ok side normal tail ends
  have no := not_involved g clean ok side tail.permitted
  simp only [contribution,req,findWhite_exact g (moveData ok).1 own,mover_after g ok side normal,
    priceAt,location,no,Bool.false_eq_true,if_false] at eq
  simp only [cost,req]
  have updated := steps.2
  arith

theorem travel_step (g : Valid 5 p.board l) (clean : Pristine p l)
    (ok : allowed p k m=true)
    (tail : Plans rem (after p k m) (record 5 p l k m) ms q out) (ends : EndsAt tg q out) :
    need tg p l (earlier p k m rem) + consumes tg p l k m ≤
      need tg (after p k m) (record 5 p l k m) rem + (if p.turn then 1 else 0) := by
  by_cases move : p.turn=white ∧ isCastle k m≠true
  · obtain ⟨side,normal⟩ := move
    have un : earlier p k m rem=rem := by simp [earlier,normal]
    rw [un]
    cases req : tg (l m.src).origin with
    | none =>
      have eq := mover_equation g clean ok side normal tail ends
      simp only [contribution,req,Nat.add_zero] at eq
      simp [consumes,side,normal,req,eq,white]
    | some goal =>
      simpa [consumes,side,normal,req,white] using
        (survivor g clean ok side normal tail ends req).1
  · have live := tail.alive (valid_step g ok) ends
    have eq := List.map_congr_left (l:=origins)
      (fun _ ha => stable g clean ok tail.permitted live ha
        (fun side normal => False.elim (move ⟨side,normal⟩)))
    simp only [need,(Plans.cons ok tail).permitted,tail.permitted,if_true,eq]
    by_cases side : p.turn=white
    · have cs : isCastle k m=true := Decidable.byContradiction (fun no => move ⟨side,no⟩)
      simp [consumes,earlier,side,cs,white,castle_last ok side cs tail.permitted,Nat.add_comm]
    · have blackTurn : p.turn=false := Bool.eq_false_iff.mpr side
      simp [consumes,earlier,side,blackTurn,white]

#print axioms travel_step
end Chess.Cpp
