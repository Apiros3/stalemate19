import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Identity.IdentityFlags
import Stalemate.Bitboard.Identity.IdentityCount
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast Flags Chess.Groups
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim}
  {k : Kind} {s : Sq} {d : Side} {cfg : Config}

theorem occupiedName {p : Sq} {g : Kind} (home : start.board p=some (d,g)) :
    p∈ids ∧ (Memo.number p<16 ↔ d=true) := by
  obtain ⟨x,y⟩ := p
  have bound : ¬x ≥ 8 := by intro bad;simp [start,bad] at home
  have hx : x∈Chess.files := List.mem_range.mpr (by arith)
  simp only [start,if_neg bound] at home
  split at home <;> try contradiction
  all_goals
    cases home
    simp [ids,origins,hx,Memo.number,index,white,black] <;> arith

theorem Aligned.atPiece (h : Aligned r x n v) (hs : s∈squares)
    (occ : n.p.board s=some (d,k)) :
    (n.l s).origin∈ids ∧ x.b.who (index s)=Memo.number (n.l s).origin ∧
    x.b.kind (x.b.who (index s))=pieceIndex k ∧ (x.b.who (index s)<16 ↔ d=true) := by
  obtain ⟨_,home⟩ := origin_exists (h.book.valid.path _ _ occ)
  obtain ⟨mem,side⟩ := occupiedName home
  have loc := loc_at (n:=n) h.book.valid hs occ rfl
  have pos := h.layout.pos _ mem
  rw [Memo.locationByte,loc] at pos
  change x.b.pos _ = index s at pos
  have known : x.b.who (index s)=Memo.number (n.l s).origin := by
    rw [←pos]
    exact h.whole.ok.back _ (Memo.number_lt _ mem) (show x.b.pos _<64 by
      rw [pos];exact square_index_bound hs)
  refine ⟨mem,known,?_,by rw [known];exact side⟩
  rw [known,h.layout.kind _ mem _ loc,occ];rfl

theorem Aligned.emptySquare (h : Aligned r x n v) (hs : s∈squares)
    (occ : n.p.board s=none) : x.b.who (index s)=32 := by
  have on := square_index_bound hs
  have lim : x.b.who (index s)≤32 := h.whole.ok.exactEmpty _ on
  by_cases low : x.b.who (index s)<32
  · have names : ∀ j ∈ List.range 32, ∃ i ∈ ids, Memo.number i=j := by decide +kernel
    obtain ⟨i,mem,tag⟩ := names _ (List.mem_range.mpr low)
    have pos : x.b.pos (x.b.who (index s))=index s := h.whole.ok.there _ on low
    rw [←tag,h.layout.pos _ mem,Memo.locationByte] at pos
    cases e : locate n i with
    | none =>
      rw [e] at pos
      change 64=index s at pos
      arith
    | some q =>
      rw [e] at pos
      obtain ⟨hq,_,_,full,_⟩ := loc_info e
      rw [square_index_unique hq hs pos,occ] at full
      contradiction
  · arith

theorem Aligned.owners (h : Aligned r x n v) (d : Side) (hs : s∈squares) :
    bit (x.b.ours (col d)) (index s)=owns n.p d s := by
  have w := h.whole.white _ (square_index_bound hs)
  have b := h.whole.black _ (square_index_bound hs)
  cases e : n.p.board s with
  | none =>
    have no := h.emptySquare hs e
    cases d <;> simp [owns,e,BitSearch.Board.ours,col,w,b,no] <;> rfl
  | some z =>
    obtain ⟨c,k⟩ := z
    obtain ⟨mem,name,_,color⟩ := h.atPiece hs e
    have lt : x.b.who (index s)<32 := by rw [name];exact Memo.number_lt _ mem
    cases d <;> cases c <;> simp [owns,e,BitSearch.Board.ours,col,w,b,Site.light,Site.dark] at color ⊢ <;> arith

theorem enum : bits.map index = List.range 64 := by decide +kernel
theorem enum_on : ∀ s ∈ bits, s∈squares := by decide +kernel

theorem Aligned.owed_eq (h : Aligned r x n v) (home : pop cfg.home = r.homeSq.length) :
    pop x.b.w - pop cfg.home = owed r n := by
  rw [home,owed,Chess.Cpp.live,Load.Wide.pop_all,←enum,List.filter_map,List.length_map]
  have eq : bits.filter (bit x.b.w ∘ index)=bits.filter (owns n.p white) :=
    List.filter_congr fun s hs => h.owners white (enum_on s hs)
  rw [eq]

#print axioms Aligned.owed_eq
end BitSearch.Correct.Physical
