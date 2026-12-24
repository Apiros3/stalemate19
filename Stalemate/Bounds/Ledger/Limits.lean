import Stalemate.Bounds.Ledger.MovePrice
import Stalemate.Bounds.Opening.OpeningCost

namespace Chess.Ledger
open Kind

def tariff (mode : Mode) (c : Side) : Int :=
  match mode with
  | .labor => if c then 1 else 0
  | .losses | .arrivals => if c then 0 else 1
  | .combined => 1

theorem cap (roof : Nat) (a : Sq) : zone roof a ≤ 1 := by
  unfold zone; split <;> omega

theorem localBound {roof : Nat} {p : Pos} {l : Labels} {k : Kind} {m : Move}
    (good : Valid roof p.board l) (ok : allowed p k m = true) (mode : Mode) :
    mass roof mode (after p k m).board (record roof p l k m) ≤
    mass roof mode p.board l + tariff mode p.turn := by
  rw [master_change roof mode l ok]
  have limit := cap roof m.dst
  rcases enemy_only ok with empty|⟨z,taken⟩
  · rw [empty]
    cases p.turn <;> cases mode <;> simp [mark,empty,value,Label.add,tariff] <;> omega
  · have reaches : 2 ≤ m.dst.2 → 2 ≤ (victim p k m).2 := by
      intro h
      unfold victim; split
      · next ep => have r := (ep_facts ok ep).2.2.2.2.2.2; simp only; omega
      · exact h
    rw [taken]
    cases turn : p.turn
    · rw [turn] at taken
      have price : zone roof m.dst ≤ (l (victim p k m)).paid := by
        unfold zone; split
        · next h => exact away_paid (good.path _ _ taken) (reaches h.1)
        · omega
      cases mode <;> simp [value,Label.add,tariff] <;> omega
    · rw [turn] at taken
      cases mode <;> simp [value,Label.add,tariff,mark,taken] <;> omega

def saving (roof : Nat) (mode : Mode) : Int :=
  match mode with
  | .labor => 0
  | .losses => 1
  | .combined | .arrivals => if roof ≤ 3 then 1 else 0

theorem quiet {p : Pos} {m : Move} {k : Kind} (l : Labels)
    (ok : allowed p k m = true) (turn : p.turn=black)
    (first : (m.dst.2=4 ∨ m.dst.2=5) ∧ p.board m.dst=none ∧ (∀ k, takeEP p k m=false))
    (roof : Nat) (mode : Mode) :
    mass roof mode (after p k m).board (record roof p l k m) ≤
    mass roof mode p.board l + tariff mode black - saving roof mode := by
  obtain ⟨rank,empty,ep⟩ := first
  have d : zone roof m.dst ≤ if roof ≤ 3 then 0 else 1 := by
    unfold zone; split <;> split <;> omega
  rw [master_change roof mode l ok,turn]
  have eq : victim p k m = m.dst := by simp [victim,ep]
  rw [eq,empty]
  cases mode <;> simp [tariff,saving,black,value] <;> split at d <;> split <;> omega
end Chess.Ledger
