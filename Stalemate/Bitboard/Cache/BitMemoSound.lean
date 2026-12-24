import Stalemate.Bitboard.Cache.BitMemo
import Stalemate.Search.Memo.MemoWire

/-! Connect an actual bitboard cache hit to the search theorem via the
existing wire proof. This deals with successful lookup, replacement,
active ancestors, and a completed failed subtree separately. -/
namespace BitSearch.Memo
open Chess Chess.Cpp Chess.Ledger Chess.Cpp.MemoDFS
set_option maxHeartbeats 900000

/-- White IDs start at a1 and Black IDs at a8, both in file order. -/
def number (i : Sq) := if i.2 < 2 then index i else 16 + (7-i.2)*8 + i.1

theorem number_lt : ∀ i ∈ ids, number i < 32 := by decide +kernel
theorem white_lt : ∀ i ∈ origins, index i < 16 := by decide +kernel

def BoardPos (b : BitSearch.Board) (i : Sq) : Nat :=
  let a := b.pos (number i)
  if a=64 then 255 else a

def BoardPawns (b : BitSearch.Board) (file : Nat) :=
  b.kind (8+file) + 16*b.kind (24+file)

def Frame.wire (x : Frame) : Wire :=
  ⟨ids.map (BoardPos x.b), origins.map (fun o => x.b.paid (index o)),
    files.map (BoardPawns x.b), x.flags⟩

variable {x y : Frame} {r : Chess.Cpp.Config} {n u : Node}
    {v w : Victim} {dead other : Sq → Kind} {g : Geo} {t t' t'' : Cache}
    {count d : Nat}

theorem Same.wire (h : Same x y) : x.wire=y.wire := by
  simp only [Frame.wire, Wire.mk.injEq, List.map_inj_left]
  refine ⟨?_,?_,?_,h.1⟩
  · intro i hi
    unfold BoardPos
    rw [h.pos (number_lt i hi)]
  · intro i hi
    exact h.paid (white_lt i hi)
  · intro i hi
    have lt : i < 8 := List.mem_range.mp hi
    rw [BoardPawns,BoardPawns,h.kind (show 8+i<32 by omega),h.kind (show 24+i<32 by omega)]

/-- Relation on the actual bytes and scalar fields of a cache-eligible
    frame. The type chosen for a dead pawn may differ between frames.
    No key, hash, probing, or search result equality enters this relation. -/
structure Encodes (r : Chess.Cpp.Config) (x : Frame) (n : Node) (v : Victim)
    (dead : Sq → Kind) : Prop where
  recorded : Recorded r n v
  bounds : Within 0 n
  turn : n.p.turn=white
  positions : ∀ i ∈ ids, x.b.pos (number i) = ((locate n i).map index).getD 64
  whitePawns : ∀ i ∈ files, x.b.kind (8+i) = pieceIndex (kindAt n dead (i,1))
  blackPawns : ∀ i ∈ files, x.b.kind (24+i) = pieceIndex (kindAt n dead (i,6))
  payments : ∀ i ∈ origins, x.b.paid (index i) = movedDigit n v i
  rights : x.b.flags = rightsDigit n.p
  enPassant : x.b.ep = (n.p.ep.map index).getD 64
  whiteLeft : x.w=n.w
  blackLeft : x.a=n.a
  castle : x.pending=n.pending.isSome
  dom : x.dom=n.doomed.toNat
  slack : x.slack=n.slack.toNat

theorem Encodes.epDigit_eq (h : Encodes r x n v dead) : x.ep=epDigit n.p.ep := by
  have seen := h.recorded.ep
  rw [Frame.ep,h.enPassant,epDigit]
  cases e : n.p.ep with
  | none => rfl
  | some s =>
    rw [e] at seen
    have ne := Nat.ne_of_lt (square_index_bound seen.1)
    simp [ne]

theorem Encodes.fits (h : Encodes r x n v dead) : x.fits := by
  have bound := h.bounds
  unfold Within at bound
  rw [Frame.fits,h.dom,h.whiteLeft,h.blackLeft,h.rights,h.epDigit_eq]
  exact ⟨by omega,h.recorded.clock.2,h.recorded.clock.1,rightsBound _,epBound h.recorded.ep⟩

theorem Encodes.flags_eq (h : Encodes r x n v dead) : x.flags=flagWord 0 n := by
  rw [Memo.flags_eq h.fits,h.dom,h.slack,h.whiteLeft,h.blackLeft,h.castle,h.rights,h.epDigit_eq]
  simp only [flagWord,h.turn,white,Bool.not_true,Bool.toNat_false]
  omega

theorem Encodes.wire (h : Encodes r x n v dead) : x.wire=packed 0 n v dead := by
  simp only [Frame.wire,packed, Wire.mk.injEq,List.map_inj_left]
  refine ⟨?_,h.payments,?_,h.flags_eq⟩
  · intro i hi
    unfold BoardPos posDigit
    rw [h.positions i hi]
    cases e : locate n i with
    | none => rfl
    | some s =>
      have ne := Nat.ne_of_lt (square_index_bound (List.mem_of_find?_eq_some e))
      simp [ne]
  · intro i hi
    rw [BoardPawns,h.whitePawns i hi,h.blackPawns i hi,pawnByte]

theorem Same.key (e : Same x y) (hx : Encodes r x n v dead) (hy : Encodes r y u w other) :
    MemoDFS.key r n=MemoDFS.key r u :=
  (packed_key_equal hx.recorded hy.recorded hx.bounds hy.bounds
    (hx.wire.symm.trans (e.wire.trans hy.wire))).2

theorem Same.answer (e : Same x y) (hx : Encodes r x n v dead) (hy : Encodes r y u w other) :
    n.rank=u.rank ∧ (search r n).found=(search r u).found :=
  (packed_answer hx.recorded hy.recorded hx.bounds hy.bounds
    (hx.wire.symm.trans (e.wire.trans hy.wire))).2

/-- The table is safe down to rank d. A frame may have been marked
    before visiting its children and be active at rank strictly above d. -/
def Admitted (r : Chess.Cpp.Config) (d : Nat) (x : Frame) :=
  ∃ n v dead, Encodes r x n v dead ∧ (n.rank≤d → (search r n).found=false)

def SafeAt (r : Chess.Cpp.Config) (d : Nat) (t : Cache) := Stored (Admitted r d) t

theorem safe_empty : SafeAt r d (Array.replicate 32768 none) := Memo.empty _

theorem SafeAt.lower (safe : SafeAt r (d+1) t) : SafeAt r d t := by
  apply Stored.mono safe
  rintro _ ⟨node,vic,stale,rep,fail⟩
  exact ⟨node,vic,stale,rep,fun h => fail (by omega)⟩

theorem safe_below (rep : Encodes r x n v dead) (rank : n.rank=d+1)
    (safe : SafeAt r (d+1) t) : SafeAt r d (access g x count t).tab :=
  Stored.preserved safe.lower ⟨n,v,dead,rep,fun h => by omega⟩

theorem no_false_hit (rep : Encodes r x n v dead) (rank : n.rank≤d)
    (safe : SafeAt r d t) (hit : (access g x count t).status=3) :
    (search r n).found=false := by
  obtain ⟨_,_,y,⟨u,w,other,hy,fail⟩,_,same⟩ := Stored.hit safe hit
  obtain ⟨rk,answer⟩ := same.answer hy rep
  exact answer.symm.trans (fail (by omega))

/-- Every safety bound previously proved remains valid on return
    from a completely explored, unsuccessful subtree. -/
def Preserves (r : Chess.Cpp.Config) (t t' : Cache) :=
  ∀ d, SafeAt r d t → SafeAt r d t'

theorem Preserves.refl (r : Chess.Cpp.Config) (t : Cache) : Preserves r t t := fun _ s => s
theorem Preserves.trans (a : Preserves r t t') (b : Preserves r t' t'') :
    Preserves r t t'' := fun d s => b d (a d s)

theorem discharged (rep : Encodes r x n v dead) (lost : (search r n).found=false) :
    Preserves r t (access g x count t).tab :=
  fun _ safe => Stored.preserved safe ⟨n,v,dead,rep,fun _ => lost⟩

#print axioms Same.key
#print axioms Same.answer
#print axioms safe_below
#print axioms no_false_hit
#print axioms discharged
end BitSearch.Memo
