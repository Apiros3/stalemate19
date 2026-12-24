import Stalemate.Bitboard.Simulation.ProbeSeries
import Stalemate.Bitboard.Board.LineInvariant
/-! A concrete relation on board slots, rights, location and payment
    bytes and clocks. Cache hits can be justified by these fields without
    assuming a second model table or the outcome of any subtree. -/
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1100000
set_option maxRecDepth 30000

structure Image (b : BitSearch.Board) (n : Node) (v : Victim) : Prop where
  pos : ∀ i ∈ ids, b.pos (Memo.number i) = Memo.locationByte n i
  kind : ∀ i ∈ ids, ∀ s, locate n i=some s →
    b.kind (Memo.number i) = pieceIndex ((n.p.board s).getD (white,.pawn)).2
  bounded : ∀ i ∈ ids, b.kind (Memo.number i)<6
  paid : ∀ i ∈ origins, b.paid (index i)=movedDigit n v i
  flags : b.flags=rightsDigit n.p
  ep : b.ep=(n.p.ep.map index).getD 64

structure Aligned (r : Chess.Cpp.Config) (x : Frame) (n : Node) (v : Victim) : Prop where
  book : Recorded r n v
  whole : Site.Whole x.b x.c
  layout : Image x.b n v
  color : x.c=if n.p.turn then 0 else 1
  w : x.w=n.w
  a : x.a=n.a
  pend : x.pending=n.pending.isSome
  dom : x.dom=n.doomed
  slack : x.slack=n.slack

def Rel (r : Chess.Cpp.Config) (x : Frame) (n : Node) := ∃ v, Aligned r x n v

variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim} {i s : Sq}
  {b : BitSearch.Board} {k : Kind} {cfg : Config}

theorem origin_id (h : i∈origins) : i∈ids := by simp [ids,h]
theorem num_white (h : i∈origins) : Memo.number i=index i := by
  rw [Memo.number,if_pos (by have := code_bounds h;omega)]

theorem loc_info (h : locate n i=some s) :
    s ∈ squares ∧ ∃ c z, n.p.board s=some (c,z) ∧ (n.l s).origin=i := by
  have info := List.find?_some h
  obtain ⟨occ,org⟩ := Bool.and_eq_true_iff.mp info
  obtain ⟨⟨c,z⟩,eq⟩ := Option.isSome_iff_exists.mp occ
  exact ⟨List.mem_of_find?_eq_some h,c,z,eq,of_decide_eq_true org⟩

theorem loc_at {z : Man} (g : Valid 5 n.p.board n.l) (hs : s∈squares)
    (occ : n.p.board s=some z) (orig : (n.l s).origin=i) : locate n i=some s := by
  cases h : locate n i with
  | none =>
    have nope := List.find?_eq_none.mp h s hs
    simp [occ,orig] at nope
  | some t =>
    obtain ⟨_,_,_,atT,origT⟩ := loc_info h
    exact congrArg some (g.distinct _ _ _ _ atT occ (origT.trans orig.symm))

theorem white_none (g : Valid 5 n.p.board n.l) (hi : i∈origins) (e : findWhite n.p n.l i=none) :
    locate n i=none := by
  cases h : locate n i with
  | none => rfl
  | some s =>
    obtain ⟨hs,c,z,occ,org⟩ := loc_info h
    obtain ⟨_,born⟩ := origin_exists (g.path _ _ occ)
    have home : ∀ j ∈ origins, (start.board j).map Prod.fst=some white := by decide +kernel
    have cEq := home i hi
    rw [org] at born
    rw [born] at cEq
    have cWhite : c = white := Option.some.inj cEq
    subst c
    have seen := (findWhite_iff (p:=n.p) g).mpr ⟨hs,occ,org⟩
    rw [e] at seen; contradiction

theorem Image.gone (h : Image b n v) (g : Valid 5 n.p.board n.l)
    (hi : i∈origins) (e : findWhite n.p n.l i=none) : b.pos (index i)=64 := by
  rw [←num_white hi,h.pos _ (origin_id hi),Memo.locationByte,white_none g hi e]
  rfl

theorem Image.alive (h : Image b n v) (g : Valid 5 n.p.board n.l)
    (hi : i∈origins) (e : findWhite n.p n.l i=some (s,k)) :
    b.pos (index i)=index s ∧ b.kind (index i)=pieceIndex k := by
  obtain ⟨hs,occ,org⟩ := findWhite_info e
  have loc := loc_at (n:=n) g hs occ org
  rw [←num_white hi,h.pos _ (origin_id hi),h.kind _ (origin_id hi) s loc,
    Memo.locationByte,loc,occ]
  exact ⟨rfl,rfl⟩

def decodePiece : Nat → Kind
  | 0 => .rook | 1 => .knight | 2 => .bishop | 3 => .queen | 4 => .king | _ => .pawn

def staleByte (b : BitSearch.Board) (i : Sq) := decodePiece (b.kind (Memo.number i))

theorem Image.loaded (h : Image b n v) (hi : i∈ids) :
    b.kind (Memo.number i)=pieceIndex (kindAt n (staleByte b) i) := by
  unfold kindAt
  split
  · have eq : ∀ j ∈ List.range 6, j=pieceIndex (decodePiece j) := by decide +kernel
    exact eq _ (List.mem_range.mpr (h.bounded i hi))
  · exact h.kind _ hi _ (by assumption)

theorem Image.rights (h : Image b n v) (sh : Bool) :
    (b.flags &&& (if sh then 2 else 1) != 0) = n.p.rights white sh := by
  rw [h.flags,rightsDigit]
  cases sh <;> cases n.p.rights white false <;> cases n.p.rights white true <;>
    cases n.p.rights black false <;> cases n.p.rights black true <;> rfl

theorem image_bytes (r : Chess.Cpp.Config) : bytes r (Rel r) := by
  rintro x n ⟨v,h⟩ hs hd ⟨_,col,sl,dom⟩
  have turn : n.p.turn=white := by rw [h.color] at col;cases a : n.p.turn <;> simp [a] at col <;> rfl
  rw [h.slack] at sl
  rw [h.dom] at dom
  refine ⟨v,staleByte x.b,h.book,⟨by decide,hs,sl,hd,dom⟩,turn,h.layout.pos,?_,?_,
    h.layout.paid,h.layout.flags,h.layout.ep,h.w,h.a,h.pend,congrArg Int.toNat h.dom,
    congrArg Int.toNat h.slack⟩
  · intro i hi
    have k : ∀ j ∈ Chess.files, (j,1) ∈ ids ∧ Memo.number (j,1)=8+j := by decide +kernel
    rw [← (k i hi).2]; exact h.layout.loaded (k i hi).1
  · intro i hi
    have k : ∀ j ∈ Chess.files, (j,6) ∈ ids ∧ Memo.number (j,6)=24+j := by decide +kernel
    rw [← (k i hi).2]; exact h.layout.loaded (k i hi).1

#print axioms image_bytes
end BitSearch.Correct.Physical
