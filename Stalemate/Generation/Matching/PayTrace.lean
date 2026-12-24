import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Matching.PayStock
/-! Summing the four balances through the trace. An opening quiet credit
is reserved only for the separate regular-quiet balance. -/
namespace Chess.Post.Match.Proof
open Ledger Kind Cpp Cpp.Survivor Endpoint Generator.Cpp Reconstruct
noncomputable section
variable {p q : Pos} {l r out : Labels} {s t i : Sq} {k z : Kind}
  {m : Move} {ms : List Move} {row : Raw} {cs rem : Option Bool} {n : Nat}
  {st : GState} {sub : List Sq} {b : Sq → Option Sq}

def allowance (c : Pot) (j : Nat) : Int :=
  match c with
  | .victims => (j/2:Nat)
  | .quiet | .regular => ((j+1)/2:Nat)
  | .both => j

/-- Charge the reserved quiet credit only if Black can still move
    for the first time in the remaining suffix. -/
def reserve (c : Pot) (p : Pos) (pending : Bool) (ms : List Move) : Int :=
  if c=.regular ∧ pending=true ∧ (if p.turn then 2 else 1) ≤ ms.length then 1 else 0

theorem timing (c : Pot) (pending : Bool) (k : Kind)
    (parity : p.turn=white ↔ (m::ms).length%2=0) :
    award c p pending + allowance c ms.length + reserve c p pending (m::ms) ≤
      allowance c (m::ms).length +
        reserve c (after p k m) (pending && p.turn) ms := by
  cases side : p.turn <;> cases pending <;> cases c <;>
    simp [side,award,reserve,after,allowance,whiteBudget,blackBudget,white] at parity ⊢
  all_goals repeat first | arith | split

theorem trace (tr : Trace 5 p l ms q out) (past : Guard.Past p l)
    (g : Ledger.Valid 5 p.board l) (turn : q.turn=white)
    (pr : Printed n st sub cs q out row) (prices : Bounds row p l ms)
    (book : Book row p l b) (pending : Bool)
    (fresh : pending=true → (p=start ∧ l=birth) ∨ Victim.First p l) :
    ∃ d, Book row q out d ∧ ∀ c,
      ledger row d c q out + reserve c p pending ms ≤ ledger row b c p l + allowance c ms.length := by
  induction tr generalizing b pending with
  | nil =>
    refine ⟨b,book,?_⟩
    intro c
    cases c <;> simp [reserve,allowance,turn,white]
  | @cons p q l out m ms k ok tail ih =>
    cases prices with
    | cons legal paid rest =>
      have same := (Groups.mover ok).symm.trans (Groups.mover legal)
      cases same
      have earlier : Guard.Past (after p k m) (record 5 p l k m) := by
        obtain ⟨startP,_,first,before⟩ := past
        exact ⟨startP,_,first,Guard.extend before ok⟩
      have later : (pending && p.turn)=true →
          (after p k m=start ∧ record 5 p l k m=birth) ∨
            Victim.First (after p k m) (record 5 p l k m) := by
        intro on
        obtain ⟨due,side⟩ := Bool.and_eq_true_iff.mp on
        rcases fresh due with ⟨rfl,rfl⟩|first
        · exact .inr (.inr ⟨_,_,ok,rfl,rfl⟩)
        · have clash := (Victim.first_action first ok).2.1
          rw [side] at clash
          contradiction
      obtain ⟨d,good,lim⟩ := ih earlier (valid_step g ok) turn pr rest
        (book.step past pr g ok tail) (pending && p.turn) later
      refine ⟨d,good,?_⟩
      intro c
      have total := lim c
      have firstStep := step (b:=b) past g ok paid c fresh
      have money := timing c pending k (history (Trace.cons ok tail) g turn).2.1
      arith

def accountMode (c : Pot) : Ledger.Mode :=
  match c with
  | .victims => .labor
  | .quiet | .regular => .losses
  | .both => .combined

theorem initial_cost (row : Raw) (n : Nat) (c : Pot) :
    ledger row (fun _ => none) c (startAt n) birth =
      Ledger.initial (accountMode c) := by
  rw [←initial_mass 5 (by decide)]
  unfold ledger stock mass
  congr 1
  apply List.map_congr_left
  intro x mem
  change unit _ _ (start.board x) _ = _
  cases hit : start.board x with
  | none => rfl
  | some u =>
    obtain ⟨side,z⟩ := u
    cases side
    · have vanish := zero_at (c:=c) (row:=row) (initial_shape mem hit).1 (Victim.zero_zone hit)
      cases c <;> simp [unit,unitPrice,value,birth,accountMode,vanish,Victim.zero_zone hit]
    · cases c <;> rfl

theorem summation (size : n=17 ∨ n=18) (pl : Plans cs (startAt n) birth ms q l)
    (len : 2≤ms.length) (lim : ms.length≤n) (h : ThroughPlans q l cs st sub)
    (pr : Printed n st sub cs q l row) :
    ∃ d, Book row q l d ∧
      ledger row d .victims q l ≤ (n:Int)-9 ∧
      ledger row d .quiet q l ≤ -7 ∧
      ledger row d .regular q l ≤ -8 ∧
      ledger row d .both q l ≤ (n:Int)-16 := by
  have first : startAt n=start ∨ startAt n=darkStart := by
    rcases size with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  have past : Guard.Past (startAt n) birth := ⟨_,[],first,.nil⟩
  have fresh : true=true → (startAt n=start ∧ birth=birth) ∨ Victim.First (startAt n) birth :=
    fun _ => first.imp (fun h => ⟨h,rfl⟩) (fun h => .inl ⟨h,rfl⟩)
  obtain ⟨d,book,money⟩ := trace pl.trace past (initial_valid 5) h.actual.mate.whiteTurn pr
    (all_links size pl len lim h pr) (initial row n) true fresh
  have opening : reserve .regular (startAt n) true ms=1 := by
    apply if_pos
    exact ⟨rfl,rfl,by split <;> arith⟩
  have a := money .victims
  have b := money .quiet
  have c := money .regular
  have e := money .both
  rw [opening] at c
  simp [initial_cost,accountMode,Ledger.initial,allowance,reserve] at a b c e
  exact ⟨d,book,by arith,by arith,by arith,by arith⟩

#print axioms summation
end
end Chess.Post.Match.Proof

