import Stalemate.Generation.Scan.ScanCertificate
import Stalemate.Bitboard.Refinement.ReplaySearch
/-! Loader for the optimized bitboard implementation, including the
    coefficient matrix derived for the numerical audit. -/
namespace Chess.Generator.Scan
open Chess.Cpp Chess.Cpp.Survivor Ledger BitSearch.Correct BitSearch.Fast

def kindOf (k : Nat) := [Kind.rook,Kind.knight,Kind.bishop,Kind.queen,Kind.king,Kind.pawn][k]?.getD Kind.pawn

def column (row : Raw) (p : Potential) (i : Nat) : Int :=
  if i<4 then 0
  else if i=20 then cm (modeOf row)
  else if i<27 then getF row (i-4)
  else if i=27 then p.base
  else p.val (kindOf ((i-28)/64)) (decodeSq ((i-28)%64))

def vector (row : Raw) (p : Potential) : Array Int :=
  Array.ofFn fun i : Fin 412 => column row p i.val

def config (g : BitSearch.Geo) (row : Raw) (p : Potential) := BitSearch.setup g (vector row p)
def load (row : Raw) := config BitSearch.geometry row (Propose.pot row)

variable (row : Raw) (p : Potential) (g : BitSearch.Geo)

private theorem getFn {n : Nat} (f : Fin n → Int) (i : Nat) (hi : i<n) :
    (Array.ofFn f)[i]! = f ⟨i,hi⟩ := by
  rw [getElem!_pos (Array.ofFn f) i (by simpa)]
  simp

theorem read (i : Nat) (hi : i<412) :
    (vector row p)[i]! = column row p i := by
  exact getFn (fun j : Fin 412 => column row p j.val) i hi

theorem target (j : Nat) (hj : j<16) :
    (vector row p)[4+j]! = getF row j := by
  rw [read _ _ _ (by omega),column,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  change getF row (4+j-4) = getF row j; rw [Nat.add_sub_cancel_left]

theorem entry (k : Kind) (s : Sq) (on : s ∈ squares) :
    (vector row p)[28+(64*pieceIndex k+index s)]! = (p.val k s : Int) := by
  have ix := square_lt on
  have pk : pieceIndex k<6 := by cases k <;> decide
  rw [read _ _ _ (by omega),column,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),Nat.add_sub_cancel_left]
  rw [show (64*pieceIndex k + index s)/64=pieceIndex k by omega,
    show (64*pieceIndex k + index s)%64=index s by omega,decode_index on]
  cases k <;> rfl

theorem size : (vector row p).size=412 := Array.size_ofFn

theorem parts :
    (config g row p).cm = (cm (modeOf row)).toNat ∧
    (config g row p).extra = getF row 17-getF row 22 ∧
    (config g row p).base = p.base ∧ (config g row p).g=g := by
  rw [config,Load.split_eq]
  obtain ⟨_,_,_,_,e,f,h,b⟩ := Load.summary g (vector row p) (Load.head g (vector row p))
  rw [f,h,b,read _ _ _ (by decide),read _ _ 21 (by decide),read _ _ 26 (by decide),
    read _ _ 27 (by decide)]
  exact ⟨rfl,rfl,rfl,e⟩

theorem location {i : Sq} (hi : i ∈ origins) :
    (config g row p).tar[index i]! = ((rowTargets row i).map (fun a => index a.square)).getD 64 := by
  have ix := (code_bounds hi).2.2
  have keep := Load.maintained g (vector row p)
  rw [config,Load.split_eq,(Load.summary g _ _).2.1,(keep.prices _ ix).1,Load.place,target row p _ ix]
  unfold rowTargets decodeTarget
  generalize getF row (index i) = v
  split
  · rfl
  · change v.toNat%64=8*(v.toNat/8%8)+v.toNat%8
    omega

theorem missing {i : Sq} (hi : i ∈ origins) :
    bit (config g row p).missing (index i) = (rowTargets row i).isNone := by
  have ix := (code_bounds hi).2.2
  apply Bool.eq_iff_iff.mpr
  have mask := rowMask_setup g (vector row p)
  change RowMask (config g row p) at mask
  rw [mask.bits _ (by omega),location row p g hi]
  simp only [rowTargets,decodeTarget]
  generalize getF row (index i) = v
  split
  · exact ⟨fun _ => rfl,fun _ => ⟨ix,rfl⟩⟩
  · change (index i < 16 ∧ 8*(v.toNat/8%8)+v.toNat%8=64) ↔ false=true
    simp only [Bool.false_eq_true,iff_false]
    omega

theorem missing_list :
    ((List.range 16).filter (bit (config g row p).missing)).length =
      (origins.filter fun i => (rowTargets row i).isNone).length := by
  have h : origins.filter (fun i => bit (config g row p).missing (index i)) =
      origins.filter fun i => (rowTargets row i).isNone :=
    List.filter_congr fun i hi => missing row p g hi
  rw [slots,List.filter_map]
  simp only [Function.comp_def,List.length_map,h]

#print axioms location
#print axioms missing_list
end Chess.Generator.Scan
