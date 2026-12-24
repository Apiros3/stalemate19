import Stalemate.Generation.Scan.ScanBridge
import Stalemate.Generation.Scan.ScanSplit
/-! A row is loaded once per promotion alternative. The cached proposal is
    used by both the numerical audit and the DFS, even after a restart. -/
namespace Chess.Generator.Scan.Ticket
open Chess.Cpp Chess.Cpp.Victim BitSearch.Fast

structure Entry where
  pot : Potential
  valid : Bool

@[noinline] def prepare (x : Raw) : Entry :=
  let out := Exec.evaluateRow x
  let sheet := Propose.build x out
  ⟨sheet.potential, if (out.1:Int) ≤ getF x 17 then
     audit (fromInput x sheet.potential) out.2 sheet.bids else true⟩

theorem prepare_checked (x : Raw) : (prepare x).valid=auditOne x := rfl
theorem prepare_cost (x : Raw) : (prepare x).pot=Propose.pot x := rfl

/-- A structure prevents eta-expansion of the final lookup. -/
structure Store where
  get : Raw → Entry

@[noinline] def table (f : Raw → Entry) : List Raw → Store
  | [] => ⟨f⟩
  | x::xs =>
    let v := f x
    let rest := table f xs
    ⟨fun y => if x=y then v else rest.get y⟩

theorem table_eq (f : Raw → Entry) (xs : List Raw) : (table f xs).get=f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [table,ih]
    funext y
    split
    · subst y; rfl
    · rfl

inductive Mode where
  | prices
  | reference
  | bitboard
  deriving BEq, Repr, DecidableEq

def ok (mode : Mode) (n : Nat) (r : Raw) : Bool :=
  match mode with
  | .prices => (Chess.Cpp.alternatives r).all auditOne
  | .reference => verify n r
  | .bitboard => fastVerify n r

@[noinline] def execute (mode : Mode) (n : Nat) (r : Raw) (f : Raw → Entry) : Bool :=
  (Chess.Cpp.alternatives r).all (fun x => (f x).valid) &&
  match mode with
  | .prices => true
  | .reference => !(Indexed.restart (fun x => (f x).pot) slot 15 1500000 r n).found
  | .bitboard => !(fastRestart (fun x => config BitSearch.geometry x (f x).pot) r n).found

@[noinline] def row (mode : Mode) (n : Nat) (r : Raw) : Bool :=
  execute mode n r (table prepare (Chess.Cpp.alternatives r)).get

theorem row_eq (mode : Mode) (n : Nat) (r : Raw) : row mode n r = ok mode n r := by
  rw [row,table_eq]
  cases mode
  · simp only [execute,ok,prepare_checked,Bool.and_true]
  · rfl
  · rfl

/-- The input language has one 23-field row per line. No visit counts,
    proposed solutions, hash digests or C++ annotations are parsed. -/
def parse (line : String) : Option Raw := do
  let xs ← (line.splitOn " ").mapM String.toInt?
  guard (xs.length=23)
  let a := xs.toArray
  guard (0 ≤ getF a 4 ∧ getF a 4 < 64 ∧ targetCodes a = true)
  return a

def lines (s : String) := (s.splitOn "\n").mapM parse

def data (s : String) := (lines s).getD []

def leaf (m : Mode) (n count : Nat) (s : String) : Bool :=
  match lines s with
  | none => false
  | some xs => decide ((n=17 ∨ n=18) ∧ 0<count ∧ xs.length=count) && xs.all (row m n)

def Pass (m : Mode) (n : Nat) (xs : List Raw) := xs.all (ok m n)=true

theorem leaf_ok {m : Mode} {n count : Nat} {s : String} (h : leaf m n count s=true) :
    (n=17 ∨ n=18) ∧ 0<count ∧ (data s).length=count ∧ Pass m n (data s) := by
  unfold leaf at h
  cases e : lines s with
  | none => simp [e] at h
  | some xs =>
    simp only [e,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [data,e,Option.getD_some,Pass]
    exact ⟨h.1.1,h.1.2.1,h.1.2.2,by rw [←show row m n=ok m n from funext (row_eq m n)]; exact h.2⟩

theorem merge {m : Mode} {n : Nat} {a b : List Raw} (x : Pass m n a) (y : Pass m n b) :
    Pass m n (a++b) := by simp only [Pass,List.all_append,Bool.and_eq_true]; exact ⟨x,y⟩

theorem audits {m : Mode} {n : Nat} {a : List Raw} (h : Pass m n a) :
    Audited a Propose.pot := by
  apply Exec.checkFiles_ok (bid:=Propose.bids)
  apply List.all_eq_true.mpr
  intro x hx
  have e := List.all_eq_true.mp h x hx
  cases m with
  | prices => exact e
  | reference | bitboard => exact (Bool.and_eq_true_iff.mp e).1

theorem checked {n : Nat} {a : List Raw} (h : Pass .reference n a)
    (ret : Retains n a) : CheckedFiles n a Propose.pot slot := verified ret h

#print axioms row_eq
#print axioms leaf_ok
#print axioms merge
#print axioms audits
#print axioms checked
end Chess.Generator.Scan.Ticket
