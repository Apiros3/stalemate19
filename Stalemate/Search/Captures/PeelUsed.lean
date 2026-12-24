import Stalemate.Search.Captures.PeelRun
namespace Chess.Cpp.Deaths
open Kind Ledger Groups Reconstruct

variable {d : Table} {q : Pos} {out : Labels} {ms : List Move}
  {r : Residual} {c : Side} {tg : Targets} {extra : Sq → Bool}
  {s : Sq} {left used : Nat} {z : Kind}

/-- The low-bit-first survivor scan, including nonmoving survivors, which
    the ordinary test skips, and omitting promotions as in survive.h. -/
def scanOrder (tg : Targets) : List Sq :=
  origins.filterMap fun a => (tg a).bind fun t =>
    if a.2=1 ∧ t.kind≠pawn then none else some t.square

def initialMask (d : Table) (tg : Targets) (extra : Sq → Bool)
    (q : Pos) (out : Labels) (left : Nat) : Residual where
  keep := fun s => (q.board s).any fun u =>
    decide (u.1=white ∧ ((out s).origin.2=1 → u.2=pawn))
  castle := d.mode.isSome
  allowance := allowance d extra tg left

def ExtraCase (mode : Option Bool) (tg : Targets) (extra : Sq → Bool) :=
  ∀ a ∈ origins, extra a=true → a.2=0 ∧ lane mode a=false ∧
    ∃ t, tg a=some t ∧ t.square=refSquare mode a

theorem picked_extra (mode : Option Bool) (tg : Targets) (out : Labels) :
    ExtraCase mode tg (actualExtra mode tg out) := by
  intro a _ hit
  cases req : tg a with
  | none => simp [actualExtra,req] at hit
  | some t =>
    simp [actualExtra,req] at hit
    exact ⟨hit.1.1,hit.1.2,_,rfl,hit.2.1⟩

theorem starting_case (named : AllNamed tg q out) :
    CaseMask d tg (initialMask d tg extra q out left) q out := by
  constructor
  · intro s z held
    have sel := held.2.1
    intro row
    simpa [initialMask,held.2.2,row] using sel
  · exact fun s z held => named _ held.1 _ held.2.2
  · cases e : d.mode <;> simp [initialMask,e]
  · intro s z held hit
    cases e : d.mode with
    | none => simp [e,involved] at hit
    | some sh => simp [initialMask,e]

theorem order_complete (valid : Valid 5 q.board out) (ends : EndsAt tg q out)
    (kin : CaseMask d tg r q out) (held : Held r q s z) :
    s ∈ scanOrder tg := by
  have name := target_named valid ends held.1 held.2.2 (kin.named _ _ held)
  have agree := kin.unpromoted s z held
  apply List.mem_filterMap.mpr
  refine ⟨_,in_origins valid held.2.2,?_⟩
  rw [name]
  simp [show ¬((out s).origin.2=1 ∧ z≠pawn) from fun h => h.2 (agree h.1)]

def Accepted (d : Table) (tg : Targets) (q : Pos) (out : Labels) (budget : Nat) :=
  ∃ extra left, ExtraCase d.mode tg extra ∧
    HomeRule d tg extra ∧
    survivorBill d extra tg + left = Keys.spend (signature q out) d.mode + budget ∧
    (∀ s z, Held (initialMask d tg extra q out left) q s z →
      (Active d out s ↔ Moving d extra (out s).origin s)) ∧
    trySet d q out (scanOrder tg) 65 (initialMask d tg extra q out left)=true

theorem accepted_actual (h : Plans d.mode {start with turn:=c} birth ms q out)
    (ends : EndsAt tg q out) (named : AllNamed tg q out)
    (turn : q.turn=white) (limit : ms.length/2 ≤ 9)
    (geom : Geometry d) (rule : HomeRule d tg (actualExtra d.mode tg out)) :
    ∃ budget, Accepted d tg q out budget ∧
      (Keys.spend (signature q out) d.mode : Int) + budget ≤ mass 5 .labor q.board out := by
  let ex := actualExtra d.mode tg out
  let left := leftOver d ex tg q out
  have chosen := chosen_home h ends geom rule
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
  refine ⟨budget,⟨ex,left,picked_extra _ _ _,rule,?_,?_,?_⟩,?_⟩
  · unfold left ex
    rw [leftOver,labor_final named]
    unfold budget
    omega
  · exact (no_failure h ends turn limit geom chosen (Nat.le_refl left)
      (initialMask d tg ex q out left) (starting_case named) rfl).1
  · apply trySet_success (no_failure h ends turn limit geom chosen (Nat.le_refl left))
      (starting_case named) rfl
    · exact fun _ _ held => order_complete valid ends (starting_case named) held
    · exact Nat.lt_succ_of_le (show size _ ≤ squares.length from List.length_filter_le _ _)
  · unfold budget
    omega

theorem minimum_scan (h : Plans d.mode {start with turn:=c} birth ms q out)
    (ends : EndsAt tg q out) (named : AllNamed tg q out)
    (turn : q.turn=white) (limit : ms.length/2 ≤ 9)
    (geom : Geometry d) (rule : HomeRule d tg (actualExtra d.mode tg out))
    (first : ∀ budget, Accepted d tg q out budget → used ≤ budget) :
    (Keys.spend (signature q out) d.mode : Int) + used ≤ mass 5 .labor q.board out := by
  obtain ⟨budget,ok,ub⟩ := accepted_actual h ends named turn limit geom rule
  have small := first budget ok
  omega

#print axioms minimum_scan
end Chess.Cpp.Deaths
