import Stalemate.Bitboard.Simulation.ProbeImage
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 2000000
set_option maxRecDepth 60000
variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim} {i s : Sq}
  {b : BitSearch.Board} {k : Kind} {cfg : Config}

theorem aligned_mode (h : Aligned r x n v) (head : Header cfg r) : mode cfg.cm n.pending := by
  rcases h.book.pending with e|e
  · rw [e]; intro _ bad; contradiction
  · rw [e];exact head.cm

theorem active_castle (h : Aligned r x n v) (ok : possibleCastle n.p n.pending = true) :
    Pieces x.b n.p n.l n.pending := by
  refine ⟨?_,fun _ hi _ _ seen => h.layout.alive h.book.valid hi seen,h.layout.rights⟩
  intro j hj no
  have miss := h.layout.gone h.book.valid hj no
  refine ⟨miss,?_⟩
  cases p : n.pending with
  | none => rfl
  | some sh =>
    rw [p] at ok
    change n.p.rights white sh=true at ok
    have ff := h.layout.rights sh
    rw [ok] at ff
    have flag : castleFlag x.b 0 sh.toNat=false := by
      cases sh <;> simp [castleFlag,bne] at ff ⊢ <;> assumption
    have live := h.whole.flags 0 sh.toNat (.inl rfl) (by cases sh <;> decide) flag
    apply Bool.eq_false_iff.mpr
    intro inv
    change decide (j=(4,0) ∨ j=corner white sh)=true at inv
    rcases of_decide_eq_true inv with rfl|rfl
    · have loc : x.b.pos (index (4,0))=4 := live.1
      omega
    · cases sh
      · have loc : x.b.pos (index (corner white false))=0 := live.2
        omega
      · have loc : x.b.pos (index (corner white true))=7 := live.2
        omega

theorem charge (h : Aligned r x n v) (head : Header cfg r) (prices : Rates cfg r.tg) :
    BitSearch.need cfg x.b x.pending = dNeed r n := by
  rw [h.pend]
  have cm := aligned_mode h head
  cases ok : possibleCastle n.p n.pending with
  | true => exact dNeed_eq prices (active_castle h ok) cm
  | false =>
    have brokenNow : broken cfg x.b n.pending.isSome=true := by
      cases p : n.pending with
      | none => rw [p] at ok;contradiction
      | some sh =>
        rw [p] at ok
        change n.p.rights white sh=false at ok
        have right := h.layout.rights sh
        rw [ok] at right
        rw [broken,cm sh p]
        simpa [bne] using right
    rw [need_sum,if_pos brokenNow,dNeed,Chess.Cpp.need,if_neg (by rw [ok];decide)]

theorem aligned_scalar (h : Aligned r x n v) (head : Header cfg r) (prices : Rates cfg r.tg) :
    Scalar cfg r x n := ⟨h.w,h.dom,h.slack,charge h head prices⟩

def startNode := Chess.Cpp.root (Chess.Cpp.Config.mk (fun _ => none) [] [] [] none 0
  ⟨0,fun _ _ => 0⟩) white 0 0 0

theorem initFields :
    (∀ i ∈ ids, init.pos (Memo.number i)=index i ∧ locate startNode i=some i ∧
      init.kind (Memo.number i)=pieceIndex ((start.board i).getD (white,.pawn)).2 ∧
      init.kind (Memo.number i)<6) ∧
    (∀ i ∈ origins, init.paid (index i)=0) := by
  rw [literal_eq];decide +kernel

theorem start_image (r : Chess.Cpp.Config) (c : Side) (w a : Nat) :
    Image init (Chess.Cpp.root r c w a 0) (fun _ => 0) := by
  have loc (i : Sq) (hi : i∈ids) : locate (Chess.Cpp.root r c w a 0) i=some i :=
    (initFields.1 i hi).2.1
  refine ⟨?_,?_,fun i hi => (initFields.1 i hi).2.2.2,?_,rfl,rfl⟩
  · intro i hi
    rw [Memo.locationByte,loc i hi];exact (initFields.1 i hi).1
  · intro i hi s eq
    rw [loc i hi] at eq
    obtain rfl := Option.some.inj eq
    exact (initFields.1 i hi).2.2.1
  · intro i hi
    rw [movedDigit,loc i (origin_id hi)]
    exact initFields.2 i hi

theorem start_rel (head : Header cfg r) (c : Side) {w a : Nat} (hw : w<16) (ha : a<16) :
    Begin cfg r (Rel r) c w a := by
  have st := initial_state head false 0 c w a
  exact ⟨_,recorded_root r c 0 hw ha,Site.initial _,start_image r c w a,
    rfl,st.w,rfl,st.pending,st.dom,st.slack⟩

#print axioms aligned_scalar
#print axioms start_rel
end BitSearch.Correct.Physical
