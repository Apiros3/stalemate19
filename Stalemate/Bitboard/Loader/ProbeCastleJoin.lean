import Stalemate.Bitboard.Loader.ProbeChoice
/-! Compose the move generation loop with the filtered source/target list.
    The only geometric inputs are equality of the between-square mask and
    the ordinary clear-line test, and equality of the attack tests. -/
namespace BitSearch.Correct.Physical.Fort
open Chess Chess.Kind Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast Flags
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

variable {cfg : Config} {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim}
  {d : Side} {sh : Bool} {i a : Sq} {src dst : U}

structure Geometry (b : BitSearch.Board) (p : Chess.Board) : Prop where
  between : ∀ {a t : Sq}, a∈squares → t∈squares →
    (geometry.between[index a*64+index t]! &&& (b.w ||| b.b) == 0) = Chess.clear p a t
  danger : ∀ {s : Sq}, s∈squares → ∀ d : Side,
    b.attacked geometry (index s) (col d) = attacked p d s

private theorem all_pieces (b : BitSearch.Board) (d : Side) :
    b.ours (col d) ||| b.ours (1-col d) = b.w ||| b.b := by
  cases d
  · change b.b ||| b.w = b.w ||| b.b
    exact UInt64.or_comm _ _
  · rfl

private theorem dst_sq (dst : U) (d : Side) (sh : Bool) :
    (dst &&& sq (index (finishSq d sh)) != 0) = bit dst (index (finishSq d sh)) := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,has_bit (square_index_bound (finish_mem d sh))]

theorem fast_test (h : Aligned r x n v) (right : n.p.rights n.p.turn sh=true)
    (geom : Geometry x.b n.p.board) (src dst : U) :
    castleIssued x.b geometry (col n.p.turn) src dst sh.toNat = castleTest n.p src dst sh := by
  have place := active h right
  have shift : (index (startSq n.p.turn)+index (finishSq n.p.turn sh))/2=index (transit n.p.turn sh) := by
    cases n.p.turn <;> cases sh <;> rfl
  have king : col n.p.turn*16+4=kingId (col n.p.turn) := by cases n.p.turn <;> rfl
  rw [castleIssued,gate h right,(enabled h _ _).mpr right,castleLand,end_sq h right,
    BitSearch.Board.check,king,place.1,place.2,shift,all_pieces,dst_sq,
    geom.between (start_mem _) (cornerData _ _).2.1,geom.danger (start_mem _) _,
    geom.danger (transit_mem ..) _]
  simp only [castleTest,Bool.not_false,Bool.and_true,Bool.and_assoc]

theorem exact_test (h : Aligned r x n v) (geom : Geometry x.b n.p.board)
    (src dst : U) (sh : Bool) :
    castleIssued x.b geometry x.c src dst sh.toNat =
    accepts n src dst (action n.p.turn sh) := by
  have colEq : x.c=col n.p.turn := h.color
  rw [colEq]
  by_cases right : n.p.rights n.p.turn sh=true
  · rw [fast_test h right geom,ref_test h right]
  · have off : castleOff x.b (col n.p.turn) sh.toNat=true := by
      have no := mt (enabled h n.p.turn sh).mp right
      cases e : castleOff x.b (col n.p.turn) sh.toNat <;> simp [e] at no ⊢
    have no : accepts n src dst (action n.p.turn sh)=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      apply right
      simpa only [short_action] using (shape h).2.2.2.2
    simp [castleIssued,off,no]

theorem pair_side (h : Aligned r x n v) (geom : Geometry x.b n.p.board)
    (src dst : U) (sh : Bool) :
    Paired (Mirrors geometry x n) (castleSide x.b geometry x.c src dst sh.toNat)
      (reference n src dst sh) := by
  have eq := exact_test h geom src dst sh
  simp only [castleSide,reference,eq]
  split
  · next play =>
    have right := (shape play).2.2.2.2
    rw [short_action] at right
    have test := play
    rw [ref_test h right] at test
    simp only [castleTest,Bool.and_eq_true] at test
    have colEq : x.c=col n.p.turn := h.color
    refine .cons ⟨castle_isIssued (colEq.symm ▸ side n.p.turn) (wing sh) (eq.trans play),?_⟩ .nil
    rw [colEq];exact paired_action h right test.1.1.2
  · exact .nil

private theorem join {α β : Type} {R : α → β → Prop} {xs ys : List α} {ts us : List β}
    (a : Paired R xs ts) (b : Paired R ys us) : Paired R (xs++ys) (ts++us) := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h ih

theorem castle_pairs (h : Aligned r x n v) (geom : Geometry x.b n.p.board)
    (src dst : U) : Paired (Mirrors geometry x n)
      (castleMoves x.b geometry x.c src dst) (subsetMoves n src dst true) := by
  rw [castleMoves,listed]
  exact join (pair_side h geom src dst false) (pair_side h geom src dst true)

#print axioms castle_pairs
end BitSearch.Correct.Physical.Fort
