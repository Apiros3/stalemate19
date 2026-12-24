import Stalemate.Search.Captures.PeelHome
namespace Chess.Cpp.Deaths
open Kind Ledger Groups Reconstruct

variable {d : Table} {p q : Pos} {l out : Labels} {ms : List Move}
  {pending : Option Bool} {r : Residual} {c : Side} {tg : Targets}
  {extra : Sq → Bool} {a s : Sq} {left used : Nat} {z : Kind}

/-- Reverse-scan criterion, expressed independently of bit order.
    No residual pass can signal "moving == before" with work left over.
    If the castle is cleared first, test the rest of that same pass. -/
def NeverStuck (d : Table) (tg : Targets) (extra : Sq → Bool)
    (q : Pos) (out : Labels) (left : Nat) :=
  ∀ r, CaseMask d tg r q out → r.allowance=allowance d extra tg left →
    (∀ s z, Held r q s z → (Active d out s ↔ Moving d extra (out s).origin s)) ∧
    (Outstanding d r q out → PeelCastle d r q out ∨ PeelOrdinary d r q out) ∧
    (PeelCastle d r q out → (∃ s z, Held r q s z ∧ Active d out s) →
      PeelOrdinary d (stripPair r d out) q out)

/-- A successful detour witness: the baseline plus the requested spare
    pays for the path increases, all returns, and the reusable left value. -/
def Passes (d : Table) (tg : Targets) (q : Pos) (out : Labels) (budget : Nat) :=
  ∃ extra left, survivorBill d extra tg + left ≤
      Keys.spend (signature q out) d.mode + budget ∧
    NeverStuck d tg extra q out left

theorem no_failure (h : Plans d.mode {start with turn:=c} birth ms q out)
    (ends : EndsAt tg q out) (turn : q.turn=white) (limit : ms.length/2 ≤ 9)
    (geom : Geometry d) (chosen : Selected d q out)
    (amount : leftOver d (actualExtra d.mode tg out) tg q out ≤ left) :
    NeverStuck d tg (actualExtra d.mode tg out) q out left := by
  intro r kin price
  have legal := legal_allowance h ends turn limit geom chosen kin price amount
  refine ⟨?_,progress h turn limit geom chosen legal,after_castle h turn limit geom chosen legal⟩
  intro s z held
  exact moving_exact h ends turn limit geom chosen held.1 held.2.2
    (kin.named _ _ held) (kin.unpromoted _ _ held)

theorem passes_actual (h : Plans d.mode {start with turn:=c} birth ms q out)
    (ends : EndsAt tg q out) (named : AllNamed tg q out)
    (turn : q.turn=white) (limit : ms.length/2 ≤ 9)
    (geom : Geometry d) (chosen : Selected d q out) :
    ∃ budget, Passes d tg q out budget ∧
      (Keys.spend (signature q out) d.mode : Int) + budget ≤ mass 5 .labor q.board out := by
  have g : Valid 5 ({start with turn:=c} : Pos).board birth := initial_valid 5
  have share : Shared (played d d.mode) {start with turn:=c} birth := by
    have zero : played d d.mode=none := by unfold played; cases d.mode <;> rfl
    rw [zero];exact shared_start
  obtain ⟨valid,sh,_,_⟩ := end_track h g pristine_start (.inr rfl)
    share (start_tracks geom g rfl) geom chosen
  have base := Keys.spend_le valid sh
  have lo := survivor_paid h ends turn limit geom chosen (actual_departed d.mode tg q out)
  rw [labor_final named] at lo
  let budget := (mass 5 .labor q.board out - Keys.spend (signature q out) d.mode).toNat
  refine ⟨budget,⟨_,_,?_,no_failure h ends turn limit geom chosen (Nat.le_refl _)⟩,?_⟩
  · rw [leftOver,labor_final named]
    unfold budget
    omega
  · unfold budget
    omega

/-- The value sought from zero upwards cannot exceed the excess paid
    by the actual survivors. This also covers the C++ cutoff used>w. -/
theorem minimum_used (h : Plans d.mode {start with turn:=c} birth ms q out)
    (ends : EndsAt tg q out) (named : AllNamed tg q out)
    (turn : q.turn=white) (limit : ms.length/2 ≤ 9)
    (geom : Geometry d) (chosen : Selected d q out)
    (first : ∀ budget, Passes d tg q out budget → used ≤ budget) :
    (Keys.spend (signature q out) d.mode : Int) + used ≤ mass 5 .labor q.board out := by
  obtain ⟨budget,passes,cap⟩ := passes_actual h ends named turn limit geom chosen
  have lo := first budget passes
  omega

#print axioms minimum_used
end Chess.Cpp.Deaths
