import Stalemate.Bitboard.Moves.ProbeCan
import Stalemate.Bitboard.Simulation.ProbeNumbers
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x y : Frame} {n : Node} {v : Victim} {ex sp : Nat}
  {k : Kind} {cfg : Config} {t : Chess.Move} {m : BitSearch.Move}

variable {s i : Sq}
theorem costAt (rates : Rates cfg r.tg) (hi : i∈origins)
    (kind : x.b.kind (index i)=pieceIndex k) (hs : s∈squares) :
    cfg.cost x.b (index i) (index s) = Chess.Cpp.cost r.tg i k s := by
  cases g : r.tg i with
  | none => simp [Chess.Cpp.cost,g,BitSearch.Config.cost,rates.missing _ hi g]
  | some a => simp [Chess.Cpp.cost,g,unit_eq rates hi g kind hs]

theorem forced_at (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) (rates : Rates cfg r.tg)
    (hs : s∈squares) (own : Chess.Groups.owns n.p white s=true) :
    bit (forcedAt cfg x.b) (index s) = ((r.tg (n.l s).origin).isSome &&
      decide (0 < Chess.Cpp.cost r.tg (n.l s).origin (asKind n.p s) s)) := by
  obtain ⟨z,occ⟩ := mine_iff.mp own
  have hi := in_origins h.book.valid occ
  have seen := (findWhite_iff h.book.valid).mpr ⟨hs,occ,rfl⟩
  obtain ⟨pos,kind⟩ := h.layout.alive h.book.valid hi seen
  have small := (code_bounds hi).2.2
  have inv := (retained_layout path geo).white.invert
  have uniq : bit (forcedAt cfg x.b) (index s)=true ↔ boundTo cfg x.b (index (n.l s).origin)=true := by
    rw [forced_iff (retained_live path geo)]
    constructor
    · rintro ⟨j,hj,chk,atS⟩
      have jkey := inv j hj (atS.symm ▸ square_lt hs)
      have ikey := inv _ small (pos.symm ▸ square_lt hs)
      rw [atS] at jkey
      rw [pos] at ikey
      rw [←ikey,jkey]
      exact chk
    · exact fun a => ⟨_,small,a,pos⟩
  apply Bool.eq_iff_iff.mpr
  rw [uniq,boundTo,pos,costAt (r:=r) (x:=x) rates hi kind hs]
  simp [bne_iff_ne,asKind,occ,absent_iff rates hi,Option.isSome_iff_ne_none]

theorem source_at (path : History cfg r x n) (h : Aligned r x n v)
    (geo : cfg.g=BitSearch.geometry) (rates : Rates cfg r.tg) (ex : Nat) (t : Chess.Move)
    (hs : t.src∈squares) (own : Chess.Groups.owns n.p n.p.turn t.src=true) :
    bit (startMask cfg x ex) (index t.src) =
       sourceOK r.tg n.p n.l n.pending ex (asKind n.p t.src) t := by
  have top : bit (~~~0) (index t.src)=true := by rw [bit_not _ (square_lt hs),bit_z];rfl
  rw [startMask,h.color,h.pend,sourceOK]
  cases side : n.p.turn with
  | false => simpa using top
  | true =>
    rw [side] at own
    have eq := forced_at path h geo rates hs own
    cases p : n.pending.isSome <;> by_cases e : ex=0 <;> simp [e,eq] <;> simpa using top
#print axioms source_at
end BitSearch.Correct.Physical
