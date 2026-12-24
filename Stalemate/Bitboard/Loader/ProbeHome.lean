import Stalemate.Bitboard.Loader.ProbeValue
import Stalemate.Bitboard.Identity.IdentityCount
/-! Equality of the loaded home mask and the union of decoded destinations.
    A square is counted once even when the row repeats a destination. -/
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Generator.Scan BitSearch.Fast Chess.Ledger Chess.Groups
set_option maxHeartbeats 900000
set_option maxRecDepth 22000

theorem push_home (g : Geo) (xs : Array Int) (h : Load.Data) {j : Nat} (hj : j<64)
    (i : Nat) : bit (Load.push g xs i h).fst j = true ↔
    bit h.fst j = true ∨ Load.place xs i=j := by
  have lim : Load.place xs i ≤ 64 := by unfold Load.place; split <;> omega
  unfold Load.push
  dsimp only
  split
  · next e =>
    have eq := beq_iff_eq.mp e
    simp [eq,show 64≠j by omega]
  · next no =>
    have ne := mt beq_iff_eq.mpr no
    rw [bit_or,Bool.or_eq_true,bit_sq (show Load.place xs i<64 by omega),decide_eq_true_eq]

theorem fold_home (g : Geo) (xs : Array Int) (h : Load.Data) {j : Nat} (hj : j<64)
    (ids : List Nat) :
    bit (ids.foldl (fun u i => Load.push g xs i u) h).fst j=true ↔
      bit h.fst j=true ∨ ∃ i∈ids, Load.place xs i=j := by
  induction ids generalizing h with
  | nil => simp
  | cons i ids ih =>
    rw [List.foldl_cons,ih,push_home g xs h hj]
    simp [or_assoc]

theorem raw_home (g : Geo) (xs : Array Int) {j : Nat} (hj : j<64) :
    bit (BitSearch.setup g xs).home j=true ↔ ∃ i∈origins, Load.place xs (index i)=j := by
  have e : List.range' 0 16=origins.map index := by decide +kernel
  rw [(setup_slice _ _).2,Load.head_eq,fold_home _ _ _ hj,e]
  simp only [Load.blank,bit_z,Bool.false_eq_true,false_or,List.mem_map]
  constructor
  · rintro ⟨i,⟨a,ha,rfl⟩,w⟩
    exact ⟨_,ha,w⟩
  · rintro ⟨a,ha,w⟩
    exact ⟨_,⟨_,ha,rfl⟩,w⟩

theorem hits_target (x : Raw) (p : Potential) {i s : Sq} (hi : i∈origins)
    (hs : s∈squares) :
    Load.place (vector x p) (index i)=index s ↔
      ((rowTargets x i).any fun t => decide (s=t.square))=true := by
  have ix := MemoDFS.square_index_bound hs
  have eq : index (decodeSq (getF x (index i)).toNat)=(getF x (index i)).toNat%64 := by
    unfold index decodeSq; omega
  rw [Load.place,target _ _ _ (code_bounds hi).2.2,rowTargets,decodeTarget]
  split
  · simp [show 64≠index s by omega]
  · simp only [Option.any_some,decide_eq_true_eq,←eq]
    have range := (mem_squares _).mp hs
    unfold index decodeSq
    constructor
    · intro e; apply Prod.ext <;> omega
    · intro e; rw [e]

theorem home_bit (g : Geo) (x : Raw) (p : Potential) {s : Sq} (hs : s∈squares) :
    bit (config g x p).home (index s) =
      (origins.any fun i => (rowTargets x i).any fun t => decide (s=t.square)) := by
  apply Bool.eq_iff_iff.mpr
  rw [config,raw_home _ _ (MemoDFS.square_index_bound hs),List.any_eq_true]
  exact ⟨fun ⟨i,hi,h⟩ => ⟨i,hi,(hits_target _ _ hi hs).mp h⟩,
    fun ⟨i,hi,h⟩ => ⟨i,hi,(hits_target _ _ hi hs).mpr h⟩⟩

theorem home_support (g : Geo) (x : Raw) (p : Potential) :
    ((List.range 64).filter (bit (config g x p).home)) =
      (fromInput x p).homeSq.map index := by
  have all : List.range 64=bits.map index := by decide +kernel
  have legal : bits ⊆ squares := by decide +kernel
  rw [all,List.filter_map]
  congr 1
  exact List.filter_congr (fun s hs => home_bit g x p (legal hs))

theorem home_length (x : Raw) : pop (load x).home =
    (fromInput x (Propose.pot x)).homeSq.length := by
  rw [Load.Wide.pop_all,load,home_support,List.length_map]

#print axioms home_length
end BitSearch.Correct.Physical
