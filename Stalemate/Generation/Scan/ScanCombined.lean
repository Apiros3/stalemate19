import Stalemate.Generation.Capture.SeedSparse
import Stalemate.Generation.Scan.ScanCertificate

/-! Share the pawn, king and officer enumeration between the two parity
    windows. The final tests still use their own budget corrections. -/
namespace Chess.Generator.Scan.Joint
open Chess.Cpp Ledger Kind Endpoint Reconstruct Chess.Generator.Cpp

theorem distribute {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.all fun a => p a && q a) = (xs.all p && xs.all q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,Bool.and_eq_true,forall_and]

def branch (odd even : CheckRow) (b : Seed) :=
  b.entries.all fun y =>
    scanWalk b.cs b.k b.totalPrice
      (fun x => (x.offer 17 b.cs b.k b.totalPrice).all (checkOffer 17 odd) &&
                (x.offer 18 b.cs b.k b.totalPrice).all (checkOffer 18 even))
      (y.s.act.length+1) y

theorem branch_eq (odd even : CheckRow) (b : Seed) :
    branch odd even b = (visit 17 odd b && visit 18 even b) := by
  simp only [branch,visit,scanWalk_eq,distribute]

def start (odd even : CheckRow) (sh : Bool × Nat) (slots : List Int)
    (cs : Option Bool) (k : Sq) (z : List Sq × Int) :=
  let b := Seed.mk sh slots cs k z.1
  if z.2 ≤ min 7 (b.remain:Int) ∧ Gate.active b=true then branch odd even b else true

theorem start_eq (odd even : CheckRow) (sh : Bool × Nat) (slots : List Int)
    (cs : Option Bool) (k : Sq) (z : List Sq × Int) :
    start odd even sh slots cs k z =
      (Gate.entry 17 odd sh slots cs k z && Gate.entry 18 even sh slots cs k z) := by
  simp only [start,Gate.entry,branch_eq]
  split <;> rfl

def kingStep (odd even : CheckRow) (sh : Bool × Nat) (slots : List Int)
    (cs : Option Bool) (k : Sq) :=
  if Gate.fastCommon ⟨sh,slots,cs,k,[]⟩ then
    ((Gate.bank cs).run k).all (start odd even sh slots cs k)
  else true

theorem kingStep_eq (odd even : CheckRow) (sh : Bool × Nat) (slots : List Int)
    (cs : Option Bool) (k : Sq) :
    kingStep odd even sh slots cs k =
      (Gate.test 17 odd sh slots cs k ((Gate.bank cs).run k) &&
       Gate.test 18 even sh slots cs k ((Gate.bank cs).run k)) := by
  simp only [kingStep,Gate.fastCommon_eq,Gate.test]
  split
  · rw [funext (start_eq odd even sh slots cs k),distribute]
  · rfl

def checkPart (odd even : CheckRow) (sh : Bool × Nat) :=
  scanCalls sh.1 pawns {rem:=sh.2} fun slots =>
    modes.all fun cs =>
      (squares.filter fun k => decide
        (k ∉ Pawnset.taken slots ∧ sh.2 + trip officerDistance cs k (4,0) king ≤ 9)).all
        (kingStep odd even sh slots cs)

theorem checkPart_eq (odd even : CheckRow) (sh : Bool × Nat) :
    checkPart odd even sh = (checkShard 17 odd sh && checkShard 18 even sh) := by
  rw [←Gate.same,←Gate.same]
  have k (s : List Int) (c : Option Bool) := funext (kingStep_eq odd even sh s c)
  simp only [checkPart,Gate.shard,scanCalls_eq,k,distribute]

def checkTogether (odd even : CheckRow) := batches.all (checkPart odd even)

theorem joint_eq (odd even : CheckRow) :
    checkTogether odd even=(checkAll 17 odd && checkAll 18 even) := by
  rw [checkTogether,funext (checkPart_eq odd even),distribute]; rfl

theorem minimum (ok : checkTogether (verify 17) (verify 18)=true) : LeastStalemate 19 :=
  Scan.minimum ((joint_eq _ _).symm.trans ok)

/-- The same split can discharge the independent results incrementally.
    Each shard may be checked in its own process. -/
theorem parts (ok : ∀ sh ∈ batches, checkPart (verify 17) (verify 18) sh=true) :
    LeastStalemate 19 :=
  minimum (List.all_eq_true.mpr ok)

#print axioms minimum
#print axioms parts
end Chess.Generator.Scan.Joint
