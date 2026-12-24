import Stalemate.Bitboard.Cache.BitMemoSound

/-! A total reference encoder for the part of BitSearch.Board read by
    BitSearch.visit. It supplies the cache invariant from any Recorded
    memo node for which the original ready guard succeeds. -/
namespace BitSearch.Memo
open Chess Chess.Cpp Chess.Ledger Chess.Cpp.MemoDFS
set_option maxHeartbeats 95000

def identityAt (j : Nat) : Sq :=
  if j<16 then decodeSq j else (j%8,7-(j-16)/8)

theorem invert : ∀ i ∈ ids, identityAt (number i)=i := by decide +kernel
theorem invertW : ∀ i ∈ origins, identityAt (index i)=i := by decide +kernel
theorem invertWP : ∀ i ∈ files, identityAt (8+i)=(i,1) := by decide +kernel
theorem invertBP : ∀ i ∈ files, identityAt (24+i)=(i,6) := by decide +kernel

def locationByte (n : Node) (o : Sq) : Nat := ((locate n o).map index).getD 64

def cellByte (n : Node) (v : Victim) (dead : Sq → Kind) (i : Nat) :=
  if i<64 then 32
  else if i<96 then locationByte n (identityAt (i-64))
  else if i<128 then pieceIndex (kindAt n dead (identityAt (i-96)))
  else movedDigit n v (identityAt (i-128))

def image (n : Node) (v : Victim) (dead : Sq → Kind) : ByteArray :=
  ⟨Array.ofFn fun i : Fin 144 => (cellByte n v dead i.val).toUInt8⟩

/-- The 64 lookup bytes and occupancy bitboards are unused by this
    specific cache operation. This is a cache image, not a playable board. -/
def representation (n : Node) (v : Victim) (dead : Sq → Kind) : BitSearch.Board :=
  ⟨image n v dead,0,0,0,0,0,0,0,0,rightsDigit n.p,(n.p.ep.map index).getD 64⟩

def asFrame (n : Node) (b : BitSearch.Board) : Frame :=
  ⟨b,n.w,n.a,n.pending.isSome,n.doomed.toNat,n.slack.toNat⟩

variable {r : Chess.Cpp.Config} {n : Node} {v : Victim} {i : Nat}
    {dead : Sq → Kind} {o : Sq} {dep : Nat}

private theorem get_at (k i : Nat) (words : Fin k → UInt8) (h : i<k) :
    (ByteArray.mk (Array.ofFn words))[i]! = words ⟨i,h⟩ := by
  let data := Array.ofFn words
  have size : data.size=k := Array.size_ofFn
  have hi : i < data.size := size.symm ▸ h
  have eq := getElem!_pos (ByteArray.mk data) i (show i < (ByteArray.mk data).size from hi)
  exact eq.trans (Array.getElem_ofFn hi)

theorem byte_eq (bound : i<144) (fit : cellByte n v dead i < 256) :
    (image n v dead)[i]!.toNat = cellByte n v dead i := by
  rw [image,get_at _ _ _ bound]
  exact UInt8.toNat_ofNat'.trans (Nat.mod_eq_of_lt fit)

attribute [local irreducible] image
theorem location_bound (n : Node) (o : Sq) : locationByte n o < 256 := by
  unfold locationByte
  cases e : locate n o with
  | none => decide
  | some s => exact Nat.lt_trans (square_index_bound (List.mem_of_find?_eq_some e)) (by decide)

theorem piece_bound (k : Kind) : pieceIndex k < 256 := by cases k <;> decide

theorem pos_eq (h : o ∈ ids) :
    (representation n v dead).pos (number o)=locationByte n o := by
  have lt := number_lt o h
  change (image n v dead)[64+number o]!.toNat = _
  have e : cellByte n v dead (64+number o)=locationByte n o := by
    rw [cellByte,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,invert o h]
  exact (byte_eq (n:=n) (dead:=dead) (v:=v) (i:=64+number o) (by omega) (by rw [e]; exact location_bound n o)).trans e

theorem kind_eq (h : i<32) :
    (representation n v dead).kind i=pieceIndex (kindAt n dead (identityAt i)) := by
  change (image n v dead)[96+i]!.toNat = _
  have e : cellByte n v dead (96+i)=pieceIndex (kindAt n dead (identityAt i)) := by
    rw [cellByte,if_neg (by omega),if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  exact (byte_eq (n:=n) (dead:=dead) (v:=v) (i:=96+i) (by omega) (by rw [e]; exact piece_bound _)).trans e

theorem paid_eq (h : o ∈ origins) (recn : Recorded r n v) :
    (representation n v dead).paid (index o) = movedDigit n v o := by
  have lt := white_lt o h
  have budget := recn.budget o
  change (image n v dead)[128+index o]!.toNat = _
  have e : cellByte n v dead (128+index o) = movedDigit n v o := by
    rw [cellByte,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      Nat.add_sub_cancel_left,invertW o h]
  exact (byte_eq (n:=n) (dead:=dead) (v:=v) (i:=128+index o) (by omega) (by rw [e,movedDigit]; split <;> omega)).trans e

theorem encode_ready (recn : Recorded r n v) (readyNow : MemoDFS.ready r n dep=true)
    (dead : Sq → Kind) :
    Encodes r (asFrame n (representation n v dead)) n v dead := by
  have limits := within_of_ready (g:=0) (by decide) readyNow
  have turn : n.p.turn=white := by
    simp only [MemoDFS.ready, Bool.and_eq_true] at readyNow
    exact readyNow.1.1.2
  refine ⟨recn,limits,turn,fun _ hi => pos_eq (n:=n) (v:=v) (dead:=dead) hi,?_,?_,fun _ hi => paid_eq (dead:=dead) hi recn,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro i hi
    have lt : i < 8 := List.mem_range.mp hi
    exact (kind_eq (n:=n) (v:=v) (dead:=dead) (show 8+i<32 by omega)).trans (by rw [invertWP i hi])
  · intro i hi
    have lt : i < 8 := List.mem_range.mp hi
    exact (kind_eq (n:=n) (v:=v) (dead:=dead) (show 24+i<32 by omega)).trans (by rw [invertBP i hi])

#print axioms encode_ready
end BitSearch.Memo
