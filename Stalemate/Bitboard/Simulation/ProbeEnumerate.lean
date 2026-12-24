import Stalemate.Bitboard.Simulation.ProbePre
import Stalemate.Bitboard.Identity.IdentityOwed
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger Chess.Groups BitSearch.Fast
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000

theorem appendPair {α β} {R : α → β → Prop} {us vs : List α} {xs ys : List β}
    (a : Correct.Paired R us xs) (b : Correct.Paired R vs ys) :
    Correct.Paired R (us++vs) (xs++ys) := by
  induction a with
  | nil => exact b
  | cons one _ ih => exact .cons one ih

theorem flatPair {α β γ : Type} {R : α → β → Prop} {l : List γ}
    {f : γ → List α} {g : γ → List β} (h : ∀ i∈l, Correct.Paired R (f i) (g i)) :
    Correct.Paired R (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact appendPair (h a (by simp)) (ih fun i hi => h _ (List.mem_cons_of_mem _ hi))

def promoteList (d : Side) (k : Kind) (t : Sq) :=
  if promotes d k t then [Kind.queen,Kind.rook,Kind.bishop,Kind.knight] else [Kind.queen]

def basicList (p : Pos) (s t : Sq) :=
  (promoteList p.turn (asKind p s) t).map fun z => Chess.Move.mk s t z

def regularFilter (n : Node) (src dst : U) (t : Chess.Move) :=
  stage n src dst t && !isCastle (asKind n.p t.src) t

def rowTarget (n : Node) (src dst : U) (s t : Sq) :=
  (basicList n.p s t).filter (regularFilter n src dst)

def rowSource (n : Node) (src dst : U) (s : Sq) :=
  if owns n.p n.p.turn s then bits.flatMap (rowTarget n src dst s) else []

theorem ordered_rows (n : Node) (src dst : U) :
    subsetMoves n src dst false = bits.flatMap (rowSource n src dst) := by
  have e : (fun a : Chess.Move => ((isCastle (asKind n.p a.src) a == false) &&
      stage n src dst a)) = regularFilter n src dst := by
    funext a; simp [regularFilter,Bool.and_comm]
  rw [subsetMoves,List.filter_filter,e,offers,List.filter_flatMap]
  congr 1
  funext s
  unfold rowSource
  split
  · rw [List.filter_flatMap]
    rfl
  · rfl

theorem promoting_ok {d : Side} {k z : Kind} {t : Sq} (hz : z∈promoteList d k t) :
    (if promotes d k t then decide (z≠.pawn ∧ z≠.king) else decide (z=Kind.queen))=true := by
  unfold promoteList at hz
  split at hz
  · next yes => rw [if_pos yes];cases z <;> simp_all
  · next no => rw [if_neg no,List.mem_singleton.mp hz];rfl

theorem own_has_kind {p : Pos} {s : Sq} (own : owns p p.turn s = true) :
    p.board s=some (p.turn,asKind p s) := by
  cases b : p.board s with
  | none => simp [owns,b] at own
  | some a =>
    obtain ⟨c,k⟩ := a
    simp [owns,b] at own
    simp [asKind,b,own]

#print axioms ordered_rows
end BitSearch.Correct.Physical
