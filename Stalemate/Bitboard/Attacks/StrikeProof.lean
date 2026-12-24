import Stalemate.Bitboard.Attacks.StrikeMath
import Stalemate.Bitboard.Attacks.StrikeRays
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast Flags
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
variable {a t u : Sq} {p : Chess.Board} {b : BitSearch.Board}

theorem betweenEq (ha : a∈squares) (ht : t∈squares) (hu : u∈squares) :
    bit geometry.between[index a*64+index t]! (index u)=Chess.between a t u := by
  by_cases live : index a≠index t ∧ Site.Table.aligned (index a) (index t)=true
  · rw [Site.Table.between (square_index_bound ha) (square_index_bound ht) live.1 live.2]
    exact Ray.exact_rays a ha t ht live.1 live.2 u hu
  · rw [Site.Table.Look.blank (square_index_bound ha) (square_index_bound ht) live,bit_z]
    symm
    apply Bool.eq_false_iff.mpr
    intro between
    apply live
    rw [straightEq ha ht]
    simp [Chess.between,Chess.mid] at between
    constructor
    · intro e
      have eq := square_index_unique ha ht e
      subst t
      omega
    · simp [Chess.orth,Chess.diag];omega

theorem Palette.occupied (pal : Palette b p) (hu : u∈squares) :
    bit (b.w ||| b.b) (index u)=(p u).isSome := by
  have w : bit b.w (index u) = (p u).any (fun z => decide (z.1=true)) := pal.color true u hu
  have d : bit b.b (index u) = (p u).any (fun z => decide (z.1=false)) := pal.color false u hu
  rw [bit_or,w,d]
  cases p u with
  | none => rfl
  | some z => cases z;rename_i c k;cases c <;> rfl

theorem Palette.clearEq (pal : Palette b p) (ha : a∈squares) (ht : t∈squares) :
    (geometry.between[index a*64+index t]! &&& (b.w ||| b.b) == 0) = Chess.clear p a t := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,Chess.clear,List.all_eq_true]
  constructor
  · intro zero u hu
    have eq := congrArg (fun x => bit x (index u)) zero
    dsimp only at eq
    rw [bit_and,betweenEq ha ht hu,pal.occupied hu,bit_z] at eq
    cases e : Chess.between a t u <;> cases v : p u <;> simp_all
  · intro good
    apply word_ext
    intro i hi
    obtain ⟨u,hu,rfl⟩ := Scan.square_enum _ hi
    rw [bit_and,betweenEq ha ht hu,pal.occupied hu,bit_z]
    have ok := good u hu
    cases e : Chess.between a t u <;> cases v : p u <;> simp [e,v] at ok ⊢

private theorem jump (p : Chess.Board) (k : Kind) (short : k=.knight ∨ k=.king)
    (on : patternAt a t k=true) : Chess.clear p a t=true := by
  apply List.all_eq_true.mpr
  intro u _
  have off : Chess.between a t u=false := by
    apply Bool.eq_false_iff.mpr
    intro active
    simp [Chess.between,Chess.mid] at active
    rcases short with rfl|rfl <;>
      simp [patternAt,Chess.near,Chess.one,Chess.two] at on <;> omega
  simp [off]

theorem Palette.manEq (pal : Palette b p) (ha : a∈squares) (ht : t∈squares)
    (d : Side) (k : Kind) (ne : k≠.pawn) :
    (bit geometry.go[pieceIndex k*64+index a]! (index t) &&
     (geometry.between[index a*64+index t]! &&& (b.w ||| b.b) == 0)) = Chess.attacks p d k a t := by
  rw [shape ha ht k ne,pal.clearEq ha ht,Chess.attacks.eq_def,Bool.and_assoc]
  congr 1
  by_cases short : k=.knight ∨ k=.king
  · by_cases active : patternAt a t k=true
    · rw [jump p k short active,Bool.and_true];rcases short with rfl|rfl <;> rfl
    · have no := Bool.eq_false_iff.mpr active
      rw [no,Bool.false_and]
      rcases short with rfl|rfl <;> exact no.symm
  · cases k <;> first | rfl | simp_all

#print axioms betweenEq
#print axioms Palette.clearEq
#print axioms Palette.manEq
end BitSearch.Correct.Physical
