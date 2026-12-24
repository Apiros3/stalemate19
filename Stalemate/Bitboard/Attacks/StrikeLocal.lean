import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Attacks.StrikeMath
import Stalemate.Bitboard.Attacks.StrikeKing
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast Flags
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
variable {a t : Sq} {p : Chess.Board} {b : BitSearch.Board}

private theorem reverse (a t : Sq) (k : Kind) : patternAt t a k=patternAt a t k := by
  apply Bool.eq_iff_iff.mpr
  cases k <;> simp [patternAt,Chess.orth,Chess.diag,Chess.near,Chess.one,Chess.two] <;> arith

private theorem backwards (a t : Sq) (d : Side) :
    (nextRank d t.2 a.2 && Chess.one t.1 a.1) =
      (decide (a≠t) && (nextRank (!d) a.2 t.2 && Chess.one a.1 t.1)) := by
  apply Bool.eq_iff_iff.mpr
  cases d <;> simp [nextRank,Chess.one,Prod.ext_iff] <;> arith

private theorem facing (ha : a∈squares) (ht : t∈squares) (k : Kind) (ne : k≠.pawn) :
    bit geometry.go[pieceIndex k*64+index t]! (index a)=
      (decide (a≠t) && patternAt a t k) := by
  rw [shape ht ha k ne,reverse a t]
  simp only [ne_comm (a:=a) (b:=t)]

def pieceTest (o : Option Man) (k : Kind) := o.any fun z => decide (z.2=k)
def hostile (o : Option Man) (d : Side) := o.any fun z => decide (z.1=(!d))

private def source (p : Chess.Board) (d : Side) (a t : Sq) :=
  let k := pieceTest (p a)
  let shape := fun i => decide (a≠t) && patternAt a t i
  let pawn := decide (a≠t) && (nextRank (!d) a.2 t.2 && Chess.one a.1 t.1)
  let here := hostile (p a) d
  ((pawn && k .pawn) || (shape .knight && k .knight) || (shape .king && k .king)) && here ||
    (((shape .rook && (k .rook || k .queen)) ||
      (shape .bishop && (k .bishop || k .queen))) && here && Chess.clear p a t)

private theorem fromBoard (pal : Palette b p) (ha : a∈squares) (ht : t∈squares) (d : Side)
    (clear : Scan.clear b geometry (index t) (index a)=Chess.clear p a t) :
    (bit (Scan.close b geometry (index t) (col d)) (index a) ||
     (bit (Scan.rays b geometry (index t) (col d)) (index a) &&
       Scan.clear b geometry (index t) (index a)))=source p d a t := by
  have pa : bit b.pa (index a)=pieceTest (p a) .pawn := pal.piece .pawn _ ha
  have ro : bit b.ro (index a)=pieceTest (p a) .rook := pal.piece .rook _ ha
  have kn : bit b.kn (index a)=pieceTest (p a) .knight := pal.piece .knight _ ha
  have bi : bit b.bi (index a)=pieceTest (p a) .bishop := pal.piece .bishop _ ha
  have qu : bit b.qu (index a)=pieceTest (p a) .queen := pal.piece .queen _ ha
  have ki : bit b.ki (index a)=pieceTest (p a) .king := pal.piece .king _ ha
  have side : bit (b.ours (1-col d)) (index a)=hostile (p a) d := by
    rw [show 1-col d=col (!d) by cases d <;> rfl]
    exact pal.color (!d) _ ha
  have g0 : bit geometry.go[index t]! (index a)=
      (decide (a≠t) && patternAt a t .rook) := by
    simpa [pieceIndex] using facing ha ht .rook (by decide)
  have g1 : bit geometry.go[64+index t]! (index a)=
      (decide (a≠t) && patternAt a t .knight) := facing ha ht .knight (by decide)
  have g2 : bit geometry.go[128+index t]! (index a)=
      (decide (a≠t) && patternAt a t .bishop) := facing ha ht .bishop (by decide)
  have g4 : bit geometry.go[256+index t]! (index a)=
      (decide (a≠t) && patternAt a t .king) := facing ha ht .king (by decide)
  simp only [Scan.close,Scan.rays,bit_or,bit_and,clear,pa,ro,kn,bi,qu,ki,side,g0,g1,g2,g4,
    hitEq ht ha,backwards a t d,source]

private theorem sourceEq (p : Chess.Board) (d : Side) (a t : Sq) :
    source p d a t =
      match p a with
      | some (c,k) => decide (c≠d) && Chess.attacks p c k a t
      | none => false := by
  unfold source
  cases p a with
  | none => simp [pieceTest,hostile]
  | some z =>
    obtain ⟨c,k⟩ := z
    by_cases same : c=d
    · subst c
      cases d <;> simp [hostile]
    · have rev : c=(!d) := by cases c <;> cases d <;> first | contradiction | rfl
      subst c
      cases k <;> simp [pieceTest,hostile,patternAt,Chess.attacks,same,Bool.and_assoc,
        Bool.and_or_distrib_left]
      rw [←Bool.and_or_distrib_left,Bool.and_assoc]

theorem Palette.fromClear (pal : Palette b p) (ht : t∈squares) (d : Side)
    (rule : ∀ a ∈ squares, Scan.clear b geometry (index t) (index a)=Chess.clear p a t) :
    b.attacked geometry (index t) (col d)=Chess.attacked p d t := by
  apply Bool.eq_iff_iff.mpr
  rw [Scan.attack_some,Chess.attacked,List.any_eq_true]
  apply exists_congr
  intro a
  apply and_congr_right
  intro ha
  rw [fromBoard pal ha ht d (rule _ ha),sourceEq]
  cases p a <;> rfl

#print axioms Palette.fromClear
end BitSearch.Correct.Physical
