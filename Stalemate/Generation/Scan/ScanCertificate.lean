import Stalemate.Generation.Scan.ScanStream
import Stalemate.Generation.Scan.ScanPotential
import Stalemate.Bitboard.Model.BitGeometry
import Stalemate.Certificate.Archive

/-! End-to-end certificate for the original recursive search. The only
    hypothesis of minimum is the value of a closed executable Boolean.
    No batch data, external prices, simulation assumptions or assumptions
    about generation are needed to state it. -/
namespace Chess.Generator.Scan
open Chess.Cpp Chess.Cpp.Victim

/-- The slot affects only memoization efficiency. Every hit also requires
    equality of the full key, as proved by Indexed.restart_eq. -/
def slot (n : Node) : Nat := Id.run do
  let mut h : UInt32 := 0
  let mut j := 0
  for i in MemoDFS.ids do
    let s := ((MemoDFS.locate n i).map index).getD 64
    h := h ^^^ BitSearch.crcTable[65*j+s]!
    j := j+1
  return h.toNat

def auditOne (row : Raw) : Bool :=
  let out := Exec.evaluateRow row
  if (out.1:Int) ≤ getF row 17 then
    let e := Propose.build row out
    audit (fromInput row e.potential) out.2 e.bids
  else true

theorem auditOne_eq (row : Raw) :
    auditOne row=Exec.checkRow Propose.pot Propose.bids row := rfl

def verify (n : Nat) (row : Raw) : Bool :=
  (Chess.Cpp.alternatives row).all auditOne &&
  !(Indexed.restart Propose.pot slot 15 1500000 row n).found

theorem verified {n : Nat} {rows : List Raw} (kept : Retains n rows)
    (ok : rows.all (verify n)=true) :
    CheckedFiles n rows Propose.pot slot := by
  have each := List.all_eq_true.mp ok
  apply Indexed.checked kept
  · apply Exec.checkFiles_ok (bid:=Propose.bids)
    apply List.all_eq_true.mpr
    intro x hx
    exact (Bool.and_eq_true_iff.mp (each x hx)).1
  · exact List.all_eq_true.mpr fun x hx => (Bool.and_eq_true_iff.mp (each x hx)).2

def check (n : Nat) := checkAll n (verify n)
/-- Parameterized so importing native modules does not launch the full scan. -/
@[noinline] def runCertificate (odd even : Nat) := check odd && check even
noncomputable abbrev certificate := runCertificate 17 18

theorem checks {n : Nat} (size : n=17 ∨ n=18) (h : check n=true) :
    CheckedFiles n (generatedRows n) Propose.pot slot :=
  verified (exhaustive size) (by rwa [check,checkAll_eq] at h)

theorem minimum (h : certificate=true) : LeastStalemate 19 := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  exact minimum_of_files (checks (.inl rfl) a) (checks (.inr rfl) b)

/-- Faster repeated checks can reuse an archive. Every generated candidate
    must be present. Duplicates and additional rows are harmless. -/
def containsAll (n : Nat) (rows : List Raw) : Bool :=
  let archive := Archive.ofList rows
  checkAll n (Archive.contains archive)

theorem retained {n : Nat} {rows : List Raw} (size : n=17 ∨ n=18)
    (inc : containsAll n rows=true) : Retains n rows := by
  rw [containsAll,checkAll_eq] at inc
  intro q l cs st sub ms pl len lim ini ready
  have mem := exhaustive size q l cs st sub ms pl len lim ini ready
  have hit := List.all_eq_true.mp inc _ mem
  simpa using hit

def reuse (n : Nat) (rows : List Raw) := containsAll n rows && rows.all (verify n)

theorem from_archive {odd even : List Raw} (a : reuse 17 odd=true)
    (b : reuse 18 even=true) : LeastStalemate 19 := by
  obtain ⟨o,x⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨e,y⟩ := Bool.and_eq_true_iff.mp b
  exact minimum_of_files (verified (retained (.inl rfl) o) x)
    (verified (retained (.inr rfl) e) y)

#print axioms minimum
#print axioms from_archive
end Chess.Generator.Scan
