import Stalemate.Bounds.Ledger.Limits
import Stalemate.Bounds.Ledger.CastleLedger
namespace Chess.Ledger

def budget (mode : Mode) (w b : Nat) : Int :=
  match mode with
  | .labor => w
  | .losses | .arrivals => b
  | .combined => (w : Int) + b

def initial (mode : Mode) : Int :=
  match mode with
  | .labor | .arrivals => 0
  | .losses | .combined => -16

theorem initial_mass (roof : Nat) (bound : roof ≤ 5) (mode : Mode) :
    mass roof mode start.board birth = initial mode := by
  have casesRoof : roof=0 ∨ roof=1 ∨ roof=2 ∨ roof=3 ∨ roof=4 ∨ roof=5 := by omega
  rcases casesRoof with rfl|rfl|rfl|rfl|rfl|rfl <;> cases mode <;> decide +kernel

theorem trace_of_play {p q : Pos} {ms : List Move} (roof : Nat) (l : Labels)
    (run : play p ms=some q) : ∃ out, Trace roof p l ms q out := by
  induction ms generalizing p l with
  | nil => simp [play] at run; subst q; exact ⟨_,.nil⟩
  | cons m ms ih =>
    cases step : move? p m with
    | none => simp [play,step] at run
    | some r =>
      simp only [play,step,Option.bind_some] at run
      obtain ⟨k,ok,rfl⟩ := step_iff.mp step
      obtain ⟨out,tr⟩ := ih (record roof p l k m) run
      exact ⟨out,.cons ok tr⟩

theorem history {p q : Pos} {roof : Nat} {l out : Labels} {ms : List Move}
    (tr : Trace roof p l ms q out) (good : Valid roof p.board l) (turn : q.turn=white) :
    Valid roof q.board out ∧ (p.turn=white ↔ ms.length%2=0) ∧
    ∀ mode, mass roof mode q.board out ≤ mass roof mode p.board l +
      budget mode (ms.length/2) ((ms.length+1)/2) := by
  induction tr with
  | nil =>
    refine ⟨good, by simp [turn], ?_⟩
    intro mode; cases mode <;> simp [budget]
  | @cons p q l out m ms k ok rest ih =>
    obtain ⟨endGood,parity,lim⟩ := ih (valid_step good ok) turn
    change ((!p.turn)=white ↔ ms.length%2=0) at parity
    refine ⟨endGood,?_,?_⟩
    · cases t : p.turn <;> simp [t,white] at * <;> omega
    intro mode
    have a := localBound good ok mode
    have b := lim mode
    simp only [List.length_cons]
    cases t : p.turn <;> cases mode <;> simp [t,white,budget,tariff] at parity a b ⊢ <;> omega

structure Bounds (roof : Nat) (b : Board) (out : Labels) (w d : Nat) : Prop where
  valid : Valid roof b out
  limit : ∀ mode, mass roof mode b out ≤ initial mode + budget mode w d - saving roof mode

theorem normalized {p q : Pos} {roof : Nat} {out : Labels} {ms : List Move}
    (tr : Trace roof p birth ms q out) (init : p=start ∨ p=darkStart)
    (n : 2 ≤ ms.length) (turn : q.turn=white) (capR : roof ≤ 5) :
    Bounds roof q.board out (ms.length/2) ((ms.length+1)/2) := by
  cases tr with
  | nil => simp at n
  | @cons _ a _ _ m tail k ok rest =>
    cases rest with
    | nil => simp at n
    | @cons _ _ _ _ m' tail' k' ok' rest' =>
      have board : p.board=start.board := by rcases init with rfl|rfl <;> rfl
      have g : Valid roof p.board birth := by rw [board]; exact initial_valid _
      have g' := valid_step g ok
      obtain ⟨fin,_,lim⟩ := history rest' (valid_step g' ok') turn
      refine ⟨fin,?_⟩
      intro mode
      have op :
          mass roof mode (after (after p k m) k' m').board
          (record roof (after p k m) (record roof p birth k m) k' m') ≤
          initial mode + budget mode 1 1 - saving roof mode := by
        have startMass : mass roof mode p.board birth = initial mode := by
          rw [board,initial_mass roof capR]
        have first : move? p m = some (after p k m) := step_iff.mpr ⟨k,ok,rfl⟩
        rcases init with rfl|rfl
        · have second : move? (after start k m) m' = some (after (after start k m) k' m') :=
            step_iff.mpr ⟨k',ok',rfl⟩
          have h := localBound g ok mode
          have j := quiet (record roof start birth k m) ok' rfl (light_reply first second) roof mode
          rw [startMass] at h
          change _ ≤ _ + tariff mode true at h
          cases mode <;> simp [budget,tariff,black] at h j ⊢ <;> omega
        · have h := quiet birth ok rfl (dark_first first) roof mode
          have j := localBound g' ok' mode
          rw [startMass] at h
          change _ ≤ _ + tariff mode true at j
          cases mode <;> simp [budget,tariff,black] at h j ⊢ <;> omega
      have tailBound := lim mode
      simp only [List.length_cons]
      cases mode <;> simp only [budget] at op tailBound ⊢ <;> omega

#print axioms normalized
end Chess.Ledger
