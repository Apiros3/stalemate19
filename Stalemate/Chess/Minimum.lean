import Stalemate.Bounds.Opening.EightPlies
import Stalemate.Chess.Loyd

/-! A reference decision procedure with a proved equivalence, for the move
    model in Rules.lean. It does not call the C++ program or assume its output.
    The large finite calculation is handled separately by the certificate. -/
namespace Chess
open Kind

theorem step_iff {p q : Pos} {m : Move} :
    move? p m = some q ↔ ∃ k, allowed p k m = true ∧ after p k m = q := by
  constructor
  · intro h
    unfold move? at h
    split at h
    · rename_i d k _
      split at h
      · exact ⟨k,by assumption,Option.some.inj h⟩
      · contradiction
    · contradiction
  · rintro ⟨k,ok,rfl⟩
    have src := ok
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at src
    simp [move?,src.1.1.1.1.2,ok]

private theorem options {p q : Pos} {s t : Sq} {z : Kind}
    (step : move? p ⟨s,t,z⟩ = some q) :
    s ∈ squares ∧ t ∈ squares ∧
    (z=queen ∨ ∃ k, promotes p.turn k t = true ∧
      allowed p k ⟨s,t,z⟩ = true ∧ z ∈ [rook,bishop,knight]) := by
  obtain ⟨k,ok,_⟩ := step_iff.mp step
  have all := ok
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at all
  exact ⟨(mem_squares s).mpr all.1.1.1.1.1.1, (mem_squares t).mpr all.1.1.1.1.1.2,by
    have pr := all.1.1.2
    by_cases h : z=queen
    · exact .inl h
    right
    split at pr
    · exact ⟨k,by assumption,ok,by cases z <;> simp_all⟩
    · simp [h] at pr⟩

theorem hasMove_iff (p : Pos) :
    hasMove p = true ↔ ∃ m q, move? p m = some q := by
  constructor
  · intro h
    obtain ⟨s,_,piece⟩ := List.any_eq_true.mp h
    split at piece
    · contradiction
    · rename_i c k e
      obtain ⟨_,opts⟩ := (Bool.and_eq_true ..).mp piece
      obtain ⟨t,_,ok⟩ := List.any_eq_true.mp opts
      rcases (Bool.or_eq_true ..).mp ok with queenStep | other
      · exact ⟨⟨s,t,queen⟩,_,step_iff.mpr ⟨k,queenStep,rfl⟩⟩
      · obtain ⟨z,_,playable⟩ := List.any_eq_true.mp ((Bool.and_eq_true ..).mp other).2
        exact ⟨⟨s,t,z⟩,_,step_iff.mpr ⟨k,playable,rfl⟩⟩
  · rintro ⟨⟨s,t,z⟩,q,move⟩
    obtain ⟨hs,ht,pr⟩ := options move
    obtain ⟨k,ok,_⟩ := step_iff.mp move
    have src := ok
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at src
    have atS : p.board s = some (p.turn,k) := src.1.1.1.1.2
    refine List.any_eq_true.mpr ⟨s,hs,?_⟩
    rw [atS]
    refine (Bool.and_eq_true ..).mpr ⟨by simp,List.any_eq_true.mpr ⟨t,ht,?_⟩⟩
    apply (Bool.or_eq_true ..).mpr
    rcases pr with h|⟨j,prom,ok',mem⟩
    · subst z; exact .inl ok
    · simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok'
      have eq : p.board s = some (p.turn,j) := ok'.1.1.1.1.2
      rw [atS] at eq
      simp at eq
      subst j
      exact .inr ((Bool.and_eq_true ..).mpr ⟨prom,List.any_eq_true.mpr ⟨z,mem,ok⟩⟩)

/-- Try all source, destination and promotion choices. -/
def next (p : Pos) (f : Pos → Bool) : Bool :=
  squares.any fun s => squares.any fun t => [queen,rook,bishop,knight].any fun z =>
    match move? p ⟨s,t,z⟩ with
    | none => false
    | some q => f q

theorem next_iff {p : Pos} {f : Pos → Bool} :
    next p f = true ↔ ∃ m q, move? p m = some q ∧ f q = true := by
  simp only [next,List.any_eq_true]
  constructor
  · rintro ⟨s,_,t,_,z,_,ok⟩
    split at ok
    · contradiction
    · rename_i q h
      exact ⟨⟨s,t,z⟩,q,h,ok⟩
  · rintro ⟨⟨s,t,z⟩,q,step,test⟩
    obtain ⟨hs,ht,hz⟩ := options step
    refine ⟨s,hs,t,ht,z,?_,by rw [step]; exact test⟩
    rcases hz with h|⟨_,_,_,mem⟩
    · simp [h]
    · exact List.mem_cons_of_mem _ mem

def finalSide : Side → Nat → Side
  | c, 0 => c
  | c, n+1 => finalSide (!c) n

theorem final_turn {p q : Pos} {ms : List Move} (run : play p ms = some q) :
    q.turn = finalSide p.turn ms.length := by
  induction ms generalizing p with
  | nil => simp [play] at run; subst q; rfl
  | cons m ms ih =>
    rw [play] at run
    cases step : move? p m with
    | none => simp [step] at run
    | some s =>
      simp [step] at run
      obtain ⟨k,_,rfl⟩ := step_iff.mp step
      exact ih run

def viable (p : Pos) (n : Nat) :=
  decide ((liveFiles p.board (finalSide p.turn n)).length ≤ 2+n)

theorem viable_of_success {p q : Pos} {ms : List Move} (r : Royals p)
    (run : play p ms = some q) (goal : stale q = true) : viable p ms.length = true := by
  apply decide_eq_true
  rw [← final_turn run]
  have kn := royals_of_play r run q.turn
  have pins := two_pins goal kn
  have lim := losses run q.turn
  omega

def seek : Nat → Pos → Bool
  | 0, p => stale p
  | n+1, p => viable p (n+1) && next p (seek n)

theorem seek_iff {p : Pos} (r : Royals p) (n : Nat) :
    seek n p = true ↔ ∃ ms : List Move, ms.length=n ∧
      ∃ q, play p ms = some q ∧ stale q = true := by
  induction n generalizing p with
  | zero => simp [seek,play]
  | succ n ih =>
    simp only [seek,Bool.and_eq_true,next_iff]
    constructor
    · rintro ⟨_,m,s,step,found⟩
      have rs : Royals s := by
        obtain ⟨k,ok,rfl⟩ := step_iff.mp step
        exact royals_after r ok
      obtain ⟨ms,len,q,run,goal⟩ := (ih rs).mp found
      exact ⟨m::ms,by simp [len],q,by simp [play,step,run],goal⟩
    · rintro ⟨ms,len,q,run,goal⟩
      refine ⟨len ▸ viable_of_success r run goal,?_⟩
      cases ms with
      | nil => contradiction
      | cons m ms =>
        simp only [List.length_cons,Nat.succ.injEq] at len
        rw [play] at run
        cases step : move? p m with
        | none => simp [step] at run
        | some s =>
          simp [step] at run
          have rs : Royals s := by
            obtain ⟨k,ok,rfl⟩ := step_iff.mp step
            exact royals_after r ok
          exact ⟨m,s,step,(ih rs).mpr ⟨ms,len,q,run,goal⟩⟩

theorem start_iff (n : Nat) : seek n start = true ↔ possibleAt n := by
  rw [seek_iff royals_start]
  unfold possibleAt
  apply exists_congr; intro ms
  cases h : play start ms <;> simp [endsStale,h]

/-- This expression has not been evaluated by the kernel. -/
noncomputable def remaining := [8,9,10,11,12,13,14,15,16,17,18].all fun n => !(seek n start)

def LeastStalemate (n : Nat) := possibleAt n ∧ ∀ k, possibleAt k → n ≤ k

theorem exact_reduction : LeastStalemate 19 ↔ remaining = true := by
  have mem : ∀ k : Nat, k ∈ [8,9,10,11,12,13,14,15,16,17,18] ↔ 8 ≤ k ∧ k < 19 := by
    intro k; simp; arith
  simp only [remaining,List.all_eq_true,Bool.not_eq_true',mem]
  constructor
  · rintro ⟨_,bound⟩ k ⟨_,lt⟩
    cases v : seek k start
    · rfl
    · exact False.elim ((Nat.not_le.mpr lt) (bound k ((start_iff k).mp v)))
  · intro none
    refine ⟨upper,?_⟩
    intro k game
    by_cases h : k < 19
    · have neg := none k ⟨lower game,h⟩
      have pos := (start_iff k).mpr game
      rw [neg] at pos
      contradiction
    · arith

#print axioms hasMove_iff
#print axioms exact_reduction
end Chess
