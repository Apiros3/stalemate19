import Stalemate.Generation.Scan.ScanVector
import Stalemate.Generation.Setup.SetupSWAR
/-! Relate the concrete bitboard loader and the certificate. This module
    is separate from the proof for the indexed search. -/
namespace Chess.Generator.Scan
open Chess.Cpp Chess.Cpp.Survivor Ledger BitSearch.Correct BitSearch.Fast

theorem header (row : Raw) (p : Potential) (g : BitSearch.Geo) :
    Header (config g row p) (fromInput row p) := by
  have h := parts row p g
  have mask : RowMask (config g row p) := rowMask_setup _ _
  constructor
  · change mode (config g row p).cm (modeOf row)
    rw [h.1]; generalize modeOf row=u
    rcases u with _|(_|_) <;> simp [mode,cm]
  · change _ = (modeOf row).isSome
    rw [h.1]; generalize modeOf row=u
    rcases u with _|(_|_) <;> rfl
  · rw [Load.pop_exact _ mask.bound]
    exact missing_list _ _ _
  · exact h.2.1
  · exact h.2.2.1

theorem atRoot (row : Raw) (p : Potential) (g : BitSearch.Geo)
    (cache : Bool) (limit : Nat) (side : Side) (w a : Nat) :
    BitSearch.Correct.State ⟨config g row p,cache,limit⟩
      (initial (config g row p) side w a) (Chess.Cpp.root (fromInput row p) side w a 0) :=
  initial_state (header _ _ _) cache limit side w a

def fastVerify (n : Nat) (row : Raw) : Bool :=
  (Chess.Cpp.alternatives row).all auditOne && !(fastRestart load row n).found

def BoardLaws (n : Nat) (row : Raw) :=
  ∀ x ∈ Chess.Cpp.alternatives row,
    Agreement (load x) (fromInput x (Propose.pot x)) slot n ∧
    LayoutRun (load x) n false ∧ (n=18 → LayoutRun (load x) n true)

theorem fast_eq {n : Nat} {row : Raw} (size : n=17 ∨ n=18) (h : BoardLaws n row) :
    fastVerify n row = verify n row := by
  have e : Cases load n (Chess.Cpp.alternatives row) := fun x mem =>
    ⟨rowMask_setup _ _,(h x mem).2⟩
  have c : Covers load Propose.pot slot (Chess.Cpp.alternatives row) n :=
    fun x mem => (h x mem).1
  rw [fastVerify,fastRestart_eq size e,restart_eq size c]
  rfl

def fastReuse (n : Nat) (rows : List Raw) := containsAll n rows && rows.all (fastVerify n)

theorem fast_sound {n : Nat} {rows : List Raw} (size : n=17 ∨ n=18)
    (h : ∀ x ∈ rows, BoardLaws n x) (ok : fastReuse n rows=true) : reuse n rows=true := by
  obtain ⟨covers,all⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨covers,List.all_eq_true.mpr ?_⟩
  intro x mem
  rw [←fast_eq size (h x mem)]
  exact List.all_eq_true.mp all x mem

theorem minimum_fast {odd even : List Raw} (o : ∀ x ∈ odd, BoardLaws 17 x)
    (e : ∀ x ∈ even, BoardLaws 18 x) (a : fastReuse 17 odd=true) (b : fastReuse 18 even=true) :
    LeastStalemate 19 :=
  from_archive (fast_sound (.inl rfl) o a) (fast_sound (.inr rfl) e b)

#print axioms atRoot
#print axioms minimum_fast
end Chess.Generator.Scan
