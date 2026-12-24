import Stalemate.Bitboard.Simulation.ProbeMinimum
/-! Decision equivalence, independently of whether either search succeeds.
    The table conditions consist solely of loader and distance checks.
    The cache replacement policy and total visits may differ. -/
namespace Chess.Generator.Scan
open Chess.Cpp Chess.Cpp.Victim Ledger BitSearch.Correct BitSearch.Fast
set_option maxHeartbeats 1400000
set_option maxRecDepth 45000

private theorem checked_input {x : Raw} (h : Physical.checkedTable x=true)
    (prices : Load.boardPrices BitSearch.geometry=true) (n : Nat) :
    Physical.Ready (load x) (fromInput x (Propose.pot x)) n := by
  obtain ⟨code,king⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  have keep : (fromInput x (Propose.pot x)).tg (4,0) ≠ none := by
    change decodeTarget (4,0) (getF x 4) ≠ none
    rw [decodeTarget,if_neg (Int.not_lt.mpr (of_decide_eq_true king))]
    simp
  have geo : (load x).g=BitSearch.geometry := (parts _ _ _).2.2.2
  have rates := (Physical.load_prices x prices code).2
  have weights := Physical.load_weights x
  have post : Physical.SafeKing (load x) (fromInput x (Propose.pot x)) :=
    fun _ _ _ _ _ path hp pre same pay =>
      Physical.Aligned.afterCheck path hp geo pre same pay
  have agreement := Physical.round_actual geo (header _ _ _) (Physical.table_ok h)
    rates (rowMask_setup _ _) (by rw [geo];exact prices) weights (Physical.home_length x) post
  exact Physical.ready (by rw [geo];exact Site.Table.checked) keep
    (Physical.matchedChanges rates weights) rates (header _ _ _) agreement n

theorem restart_decision {n : Nat} {x : Raw} (size : n=17 ∨ n=18)
    (prices : Load.boardPrices BitSearch.geometry=true)
    (tables : Physical.checkedRowTables x=true) (hash : Node → Nat) :
    (fastRestart load x n).found=(Indexed.restart Propose.pot hash 15 1500000 x n).found := by
  have covers : Physical.Covers load Propose.pot (Chess.Cpp.alternatives x) n :=
    fun y mem => checked_input (List.all_eq_true.mp tables y mem) prices n
  have stable : Cases load n (Chess.Cpp.alternatives x) := by
    intro y _
    have geo : (load y).g=BitSearch.geometry := (parts _ _ _).2.2.2
    have inv := row_preserved Site.actualRule _ geo
    exact ⟨rowMask_setup _ _,runs inv _ _,fun _ => runs inv _ _⟩
  rw [fastRestart_eq size stable,Physical.restart size covers hash]

theorem verify_equivalent {n : Nat} {x : Raw} (size : n=17 ∨ n=18)
    (prices : Load.boardPrices BitSearch.geometry=true)
    (tables : Physical.checkedRowTables x=true) :
    fastVerify n x=verify n x := by
  rw [fastVerify,verify,restart_decision size prices tables slot]

theorem checked_equivalent {n : Nat} {x : Raw} (size : n=17 ∨ n=18)
    (prices : Load.boardPrices BitSearch.geometry=true)
    (tables : Physical.checkedRowTables x=true) :
    checkedRow n x=verify n x := by
  have first : x∈Chess.Cpp.alternatives x := by unfold Chess.Cpp.alternatives;split <;> simp
  have check := List.all_eq_true.mp tables x first
  have code := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).1
  rw [checkedRow,if_pos code,verify_equivalent size prices tables]

theorem pass_equivalent {n : Nat} (size : n=17 ∨ n=18)
    (prices : Load.boardPrices BitSearch.geometry=true)
    (tables : checkAll n Physical.checkedRowTables=true) :
    checkAll n (checkedRow n)=check n := by
  rw [checkAll_eq] at tables
  rw [check,checkAll_eq,checkAll_eq]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,List.all_eq_true]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro mem
  rw [checked_equivalent size prices (List.all_eq_true.mp tables x mem)]

theorem accelerated_equivalent
    (prices : Load.boardPrices BitSearch.geometry=true)
    (tables : Joint.checkTogether Physical.checkedRowTables Physical.checkedRowTables=true) :
    accelerated=certificate := by
  rw [Joint.joint_eq] at tables
  obtain ⟨odd,even⟩ := Bool.and_eq_true_iff.mp tables
  change (Load.boardPrices BitSearch.geometry &&
      Joint.checkTogether (checkedRow 17) (checkedRow 18)) = (check 17 && check 18)
  rw [prices,Bool.true_and,Joint.joint_eq,pass_equivalent (.inl rfl) prices odd,
    pass_equivalent (.inr rfl) prices even]

#print axioms restart_decision
#print axioms verify_equivalent
#print axioms accelerated_equivalent
end Chess.Generator.Scan
