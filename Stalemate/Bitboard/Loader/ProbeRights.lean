import Stalemate.Bitboard.Loader.ProbeOffers
import Stalemate.Bitboard.Attacks.StrikeScan
import Stalemate.Bitboard.Attacks.StrikeKing
namespace BitSearch.Correct.Physical.Fort
open Chess Chess.Kind Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast Flags
set_option maxHeartbeats 800000
set_option maxRecDepth 18000

variable {cfg : Config} {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim}
  {d : Side} {sh : Bool} {i a : Sq} {u : Man}

theorem short_action (d : Side) (sh : Bool) : short (action d sh)=sh := by cases sh <;> rfl

theorem joint (d : Side) (sh : Bool) : isCastle king (action d sh)=true := by cases sh <;> rfl

theorem enabled (h : Aligned r x n v) (d : Side) (sh : Bool) :
    castleOff x.b (col d) sh.toNat=false ↔ n.p.rights d sh=true := by
  rw [←read,←h.layout.flags,castleOff,beq_eq_false_iff_ne,right,bne_iff_ne]
  cases d <;> cases sh <;> rfl

private theorem all_flags (h : Aligned r x n v) (right : n.p.rights d sh=true) :
    x.b.flags &&& (3 <<< (2*col d)) != 0 := by
  have off : x.b.flags &&& (1 <<< (sh.toNat+2*col d))≠0 :=
    beq_eq_false_iff_ne.mp ((enabled h d sh).mpr right)
  rw [bne_iff_ne]
  intro z
  have common : (3 <<< (2*col d)) &&& (1 <<< (sh.toNat+2*col d)) = 1 <<< (sh.toNat+2*col d) := by
    cases d <;> cases sh <;> decide
  apply off
  rw [←common,←Nat.and_assoc,z,Nat.zero_and]

theorem active (h : Aligned r x n v) (right : n.p.rights d sh=true) :
    x.b.pos (kingId (col d))=index (startSq d) ∧
    x.b.pos (rookId (col d) sh.toNat)=index (corner d sh) := by
  have allowed : castleFlag x.b (col d) sh.toNat=false := by
    have e : castleFlag x.b (col d) sh.toNat=castleOff x.b (col d) sh.toNat := by
      cases d <;> cases sh <;> rfl
    rw [e];exact (enabled h d sh).mpr right
  obtain ⟨a,b⟩ := h.whole.flags _ _ (side d) (wing sh) allowed
  rw [a,b]
  cases d <;> cases sh <;> exact ⟨rfl,rfl⟩

theorem start_data (d : Side) :
    startSq d∈ids ∧ Memo.number (startSq d)=kingId (col d) := by cases d <;> decide +kernel

private theorem preserve {s : Sq} {w : Man} {l : Label}
    (p : Journey 5 s w l) (home : start.board l.origin=some u) (officer : u.2≠pawn) : w=u := by
  induction p with
  | initial seen => exact Option.some.inj (seen.symm.trans home)
  | @moved p k m a _ _ ih =>
    have same : (p.turn,k)=u := ih home
    have np : k≠pawn := by rw [←same] at officer;exact officer
    simpa [promotes,np] using same
  | joint _ ih => exact ih home

private theorem original (h : Aligned r x n v) (home : start.board i=some u)
    (officer : u.2≠pawn) (loc : locate n i=some i) : n.p.board i=some u ∧ (n.l i).origin=i := by
  obtain ⟨_,c,k,occ,label⟩ := loc_info loc
  have eq := preserve (h.book.valid.path _ _ occ) (show start.board (n.l i).origin=some u by
    rw [label]; exact home) officer
  exact ⟨occ.trans (congrArg some eq),label⟩

theorem officers (h : Aligned r x n v) (right : n.p.rights d sh=true) :
    n.p.board (startSq d)=some (d,king) ∧ n.p.royal d=startSq d ∧
    n.p.board (corner d sh)=some (d,rook) ∧ (n.l (corner d sh)).origin=corner d sh := by
  have pos := (active h right).1
  have eq : col d*16+4=kingId (col d) := by cases d <;> rfl
  have loc := h.kingAt d
  rw [eq,pos] at loc
  have atHome := square_index_unique (start_mem d) loc.2 loc.1
  have kingAt := h.book.royals d
  rw [←atHome] at kingAt
  exact ⟨kingAt,atHome.symm,original h (by cases d <;> cases sh <;> rfl)
    (show rook≠pawn by decide) (h.currentRook right).2⟩

theorem gate (h : Aligned r x n v) (right : n.p.rights d sh=true) (src : U) :
    castleGate x.b (col d) src=bit src (index (startSq d)) := by
  have start := (active h right).1
  rw [castleGate,all_flags h right,Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  rw [Scan.nonzero]
  constructor
  · rintro ⟨a,ha,on⟩
    rw [bit_and,bit_and,h.whole.ki _ (square_index_bound ha)] at on
    obtain ⟨⟨b,own⟩,roy⟩ := by simpa only [Bool.and_eq_true] using on
    obtain ⟨_,color,pos⟩ := h.whole.owner (side d) (square_index_bound ha) own
    have same : x.b.who (index a)=kingId (col d) := by
      cases d <;> simp [Site.roy,col,kingId] at roy color ⊢ <;> omega
    rw [same,start] at pos
    rwa [pos]
  · intro on
    have hs := square_index_bound (start_mem d)
    have who : x.b.who (index (startSq d))=kingId (col d) := by
      rw [←start]
      exact h.whole.ok.back _ (by cases d <;> decide) (h.whole.live _ (side d))
    refine ⟨_,start_mem d,?_⟩
    rw [bit_and,bit_and,on,h.whole.ki _ hs,who,h.owners d (start_mem d),
      Chess.Groups.owns,(officers h right).1]
    cases d <;> rfl

theorem end_sq (h : Aligned r x n v) (right : n.p.rights d sh=true) :
    kingEnd x.b (col d) sh.toNat=index (finishSq d sh) := by
  rw [kingEnd,(active h right).1]
  cases d <;> cases sh <;> rfl

#print axioms gate
end BitSearch.Correct.Physical.Fort
