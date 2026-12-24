import Stalemate.Bitboard.Traversal.BitCriterion
import Stalemate.Certificate.Batch

namespace BitSearch.Correct
open Chess Chess.Cpp Chess.Ledger Chess.Kind

/-- These 5 × 64 × 64 distance checks are shared by all rows using a
    common geometry. -/
def gridCheck (g : Geo) :=
  [rook,knight,bishop,queen,king].all fun k =>
    squares.all fun s => squares.all fun u =>
      decide (BitSearch.distance g (pieceIndex k) (index s) (index u) =
              Chess.Cpp.distance k s u)

/-- Only 16 targets and at most 16 × 64 prices vary with a row. -/
def rateCheck (cfg : BitSearch.Config) (tg : Targets) :=
  origins.all fun o =>
    match tg o with
    | none => decide (cfg.tar[index o]! = 64)
    | some t =>
      decide (t.square ∈ squares ∧ cfg.tar[index o]! = index t.square ∧
        cfg.kind[index o]! = pieceIndex t.kind) &&
      squares.all fun s => decide (cfg.prices[64*index o+index s]!.toNat =
        if o.2=1 ∧ t.kind ≠ pawn then promotionCost s t else Chess.Cpp.distance t.kind s t.square)

theorem rates_of_checks {cfg : BitSearch.Config} {tg : Targets}
    (g : gridCheck cfg.g=true) (r : rateCheck cfg tg=true) : Rates cfg tg := by
  simp only [gridCheck, List.all_eq_true,decide_eq_true_eq] at g
  unfold rateCheck at r
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi off
    have eq := List.all_eq_true.mp r i hi
    simpa [off] using eq
  · intro i hi t on
    have eq := List.all_eq_true.mp r i hi
    rw [on] at eq
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp eq).1
  · intro i hi t on s hs
    have eq := List.all_eq_true.mp r i hi
    rw [on] at eq
    exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp eq).2 s hs)
  · intro k officer
    apply g k
    cases k <;> first | decide | contradiction

structure Header (cfg : BitSearch.Config) (r : Chess.Cpp.Config) : Prop where
  cm : mode cfg.cm r.castle
  pending : (cfg.cm != 0) = r.castle.isSome
  missing : pop cfg.missing = (origins.filter fun i => (r.tg i).isNone).length
  extra : cfg.extra = r.extra
  base : cfg.base = r.pot.base

theorem initial_state {cfg : BitSearch.Config} {r : Chess.Cpp.Config}
    (h : Header cfg r) (cache : Bool) (limit : Nat) (side : Side) (w a : Nat) :
    State ⟨cfg,cache,limit⟩ (initial cfg side w a) (Chess.Cpp.root r side w a 0) := by
  refine ⟨rfl,?_,?_,h.pending,h.cm,started side r.castle⟩
  · simp [initial,Chess.Cpp.root,h.extra]
  · simp [initial,Chess.Cpp.root,h.extra,h.base,h.missing]

def bitCheck {n} (b : Verification.Batch n) (load : Row → BitSearch.Config) :=
  Victim.Exec.checkFiles b.rows b.prices b.bids &&
    (b.rows.all fun x => !(restart load x n).found)

def Representation {n} (b : Verification.Batch n) (load : Row → BitSearch.Config) : Prop :=
  ∀ x ∈ b.rows, Covers load b.prices b.slot (alternatives x) n

theorem bit_eq {n} {b : Verification.Batch n} {load : Row → BitSearch.Config}
    (size : n=17 ∨ n=18) (ok : Representation b load) : bitCheck b load = b.check := by
  rw [bitCheck,files size ok]
  rfl

theorem minimum {oddBatch : Verification.Batch 17} {evenBatch : Verification.Batch 18}
    {load17 load18 : Row → BitSearch.Config}
    (g17 : Post.Pipeline 17 oddBatch.rows oddBatch.engine)
    (g18 : Post.Pipeline 18 evenBatch.rows evenBatch.engine)
    (r17 : Representation oddBatch load17) (r18 : Representation evenBatch load18)
    (pass17 : bitCheck oddBatch load17=true) (pass18 : bitCheck evenBatch load18=true) :
    LeastStalemate 19 := by
  rw [bit_eq (.inl rfl) r17] at pass17
  rw [bit_eq (.inr rfl) r18] at pass18
  exact Verification.minimum oddBatch evenBatch g17 g18 pass17 pass18

#print axioms initial_state
#print axioms rates_of_checks
#print axioms minimum
end BitSearch.Correct
