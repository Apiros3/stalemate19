import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Frames.FrameTight
import Stalemate.Generation.Frames.FrameKing
namespace Chess.Generator.Scan.Rapid
open Kind Ledger Endpoint Reconstruct Branch Chess.Cpp Chess.Generator.Cpp
open scoped Chess.Generator.Scan.Run Chess.Generator.Scan.Seed
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

theorem every_eq {α : Type} (p : α → Bool) (xs : List α) : every p xs=xs.all p := by
  induction xs <;> simp_all [every]

theorem min_bound (x y z : Int) : x ≤ min y z ↔ x ≤ y ∧ x ≤ z := by
  rw [Int.min_def];split <;> arith

theorem boundH (h a w : Int) :
    h+a-min a w < 9 ↔ h<9 ∧ a≤8+w-h := by rw [Int.min_def];split <;> arith

theorem boundN (n a w : Int) :
    n ≤ min a w + 1 ↔ n ≤ a+1 ∧ n ≤ w+1 := by rw [Int.min_def];split <;> arith

theorem boundI (h a d c w r n : Int) :
    h+a+d+c-w-min c (r+w-n) ≤ 9 ↔
      a≤9+w-h-d ∧ a+(n-r) ≤ 9+2*w-h-d-c := by rw [Int.min_def];split <;> arith

theorem boundJ (p c t w r n : Int) :
    p+c+t ≤ 9+2*min c (r+w-n) ↔
      p+c+t ≤ 9+2*c ∧ 2*(n-r) ≤ 9+2*w-p-c-t := by rw [Int.min_def];split <;> arith

theorem allows_eq (y : Budget) (z : Officer) :
    (viable y && allows y (limits y) z) =
    (localCuts y z && (!y.plain || finalCuts y z)) := by
  apply Bool.eq_iff_iff.mpr
  by_cases free : z.frozen &&& y.ps.taken=0 <;>
  cases e : y.plain <;>
    simp only [viable,allows,limits,localCuts,finalCuts,saved,room,e,
      Bool.and_eq_true,decide_eq_true_eq,Bool.not_false,Bool.not_true,Bool.true_or,
      Bool.false_or,Bool.false_eq_true,false_implies,true_implies,if_true,if_false,
      and_true,min_bound,free,and_false,true_and,false_and,boundH,boundI,boundN,boundJ,
      Int.add_zero]
  · constructor
    · rintro ⟨h,home,⟨a,d⟩,w,n,i⟩
      exact ⟨home,⟨by arith,a⟩,⟨n,w⟩,d,i⟩
    · rintro ⟨home,⟨h,a⟩,⟨n,w⟩,d,i⟩
      exact ⟨by arith,home,⟨a,d⟩,w,n,i⟩
  · constructor
    · rintro ⟨⟨h,own,p⟩,home,⟨a,d⟩,w,n,i,j⟩
      have h' : (y.h:Int)<9 := by arith
      exact ⟨⟨home,⟨h',a⟩,⟨by arith,by arith⟩,d,i⟩,own,⟨n,w⟩,⟨h',a⟩,⟨d,i⟩,p,j⟩
    · rintro ⟨⟨home,_,_,_⟩,own,⟨n,w⟩,⟨h,a⟩,⟨d,i⟩,p,j⟩
      exact ⟨⟨by arith,own,p⟩,home,⟨a,d⟩,w,n,i,j⟩

theorem each_eq (fn : Callback) (b : Seed) (y : Budget) (z : Officer)
    (hy : y=prepare b) (hz : z=encoded b) :
    (if viable y && allows y (limits y) z then commit fn b y z hy hz else true) =
      process fn b y z hy hz := by
  rw [allows_eq]
  cases e : y.plain <;> simp [commit,process,e]
  exact Bool.or_assoc _ _ _

theorem tight_eq (fn : Callback) (sh : Bool × Nat) (slots : List Int) (f : Fixed)
    (hf : f=fixed sh slots) (cs : Option Bool) (k : Sq) :
    runTight fn sh slots f hf cs k=runKing fn sh slots cs k := by
  subst f
  let y := budget (fixed sh slots) sh.2 cs k
  have eq : prepare ⟨sh,slots,cs,k,[]⟩=y := rfl
  unfold runTight runKing
  dsimp only
  rw [every_eq]
  by_cases commonOK : common y=true
  · by_cases good : viable y=true
    · simp only [eq,show budget (fixed sh slots) sh.2 cs k=y from rfl,
        commonOK,good,Bool.true_and,if_true]
      congr 1
      funext z
      simpa only [good,Bool.true_and] using
        each_eq fn ⟨sh,slots,cs,k,z.val.act⟩ y z.val rfl (inCatalog sh slots z.property)
    · simp only [eq,show budget (fixed sh slots) sh.2 cs k=y from rfl,
        commonOK,Bool.true_and,good,if_false,if_true]
      symm
      apply List.all_eq_true.mpr
      intro z _
      rw [←each_eq]
      simp [good]
  · simp only [eq,show budget (fixed sh slots) sh.2 cs k=y from rfl,commonOK,Bool.and_eq_true,
      Bool.false_eq_true,false_and,if_false]

theorem runAll_eq (fn : Callback) (odd even : CheckRow)
    (same : ∀ b y,fn b y=original odd even b y) (sh : Bool × Nat) (slots : List Int) :
    runAll fn sh slots =
      (modes.all fun cs =>
        (squares.filter fun k => decide
          (k ∉ Pawnset.taken slots ∧ sh.2+trip officerDistance cs k (4,0) king ≤ 9)).all
            (Joint.kingStep odd even sh slots cs)) := by
  simp only [runAll]
  congr 1
  funext cs
  rw [kingSquares_eq]
  congr 1
  funext k
  rw [tight_eq, kingStep_eq fn odd even same]

#print axioms runAll_eq
end Chess.Generator.Scan.Rapid
