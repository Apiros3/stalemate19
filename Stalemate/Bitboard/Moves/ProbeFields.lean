import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bitboard.Simulation.ProbeMatch
import Stalemate.Generation.Scan.ScanBridge
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1300000
set_option maxRecDepth 30000

variable {r : Chess.Cpp.Config} {x y : Frame} {n : Node} {v : Victim} {i s : Sq}
  {k : Kind} {cfg : Config} {t : Chess.Move} {m : BitSearch.Move}

def Weights (cfg : Config) (r : Chess.Cpp.Config) :=
  ∀ k, ∀ s ∈ squares, cfg.value (pieceIndex k) (index s) = (r.pot.val k s : Int)

theorem indexKnown (g : Valid 5 n.p.board n.l) {c : Side}
    (occ : n.p.board s=some (c,k)) : (n.l s).origin ∈ ids := by
  obtain ⟨z,home⟩ := origin_exists (g.path _ _ occ)
  have exists_id : ∀ u ∈ squares, (start.board u).isSome → u∈ids := by decide +kernel
  apply exists_id
  · generalize (n.l s).origin=a at *
    obtain ⟨u,w⟩ := a
    rw [mem_squares]
    constructor
    · apply Decidable.byContradiction; intro h
      simp [start,show u≥8 by arith] at home
    · apply Decidable.byContradiction; intro h
      simp [start,show w≥8 by arith,show w≠0 by arith,show w≠1 by arith,
        show w≠6 by arith,show w≠7 by arith] at home
  · rw [home]; rfl

theorem fieldsAt (h : Aligned r x n v) {c : Side} {j : Nat}
    (hs : s∈squares) (occ : n.p.board s=some (c,k))
    (tag : j=Memo.number (n.l s).origin) :
    x.b.pos j=index s ∧ x.b.kind j=pieceIndex k := by
  have mem := indexKnown h.book.valid occ
  have loc := loc_at (n:=n) h.book.valid hs occ rfl
  rw [tag,h.layout.pos _ mem,h.layout.kind _ mem _ loc,Memo.locationByte,loc,occ]
  exact ⟨rfl,rfl⟩

theorem numbered (j : Nat) (hj : j<32) : ∃ i∈ids, j=Memo.number i := by
  have all : ∀ a ∈ List.range 32, ∃ o ∈ ids, a=Memo.number o := by decide +kernel
  exact all _ (List.mem_range.mpr hj)

theorem bounds (whole : Site.Whole x.b x.c) (side : x.c=0 ∨ x.c=1)
    (issued : Issued cfg.g x.b x.c m) : m.cap≤32 ∧ m.castle≤32 := by
  cases issued with
  | normal a t p ha ht =>
    refine ⟨?_,Nat.le_refl _⟩
    change regCap x.b a t ≤ 32
    unfold regCap
    split
    · exact whole.ok.exactEmpty _ (Nat.xor_lt_two_pow (n:=6) ht (by decide))
    · exact whole.ok.exactEmpty _ ht
  | fortify j hj =>
    simp only [longMove,rookId]
    arith

theorem fortEq (h : Aligned r x n v) (ok : allowed n.p k t=true)
    (eq : Matched n m k t) (bound : m.castle≤32) :
    m.castle=32 ↔ isCastle k t=false := by
  constructor
  · intro e
    apply Bool.eq_false_iff.mpr
    intro c
    have mem := indexKnown h.book.valid (castle_info ok c).2.2.2.1
    have he := (eq.fort _ mem).mpr ⟨c,rfl⟩
    have := Memo.number_lt _ mem
    arith
  · intro no
    apply Decidable.byContradiction; intro ne
    obtain ⟨i,hi,key⟩ := numbered m.castle (by arith)
    exact Bool.noConfusion (no.symm.trans ((eq.fort i hi).mp key).1)

theorem takenEmpty (eq : Matched n m k t) (bound : m.cap≤32)
    (emp : n.p.board (victim n.p k t)=none) : m.cap=32 := by
  apply Decidable.byContradiction; intro ne
  obtain ⟨i,hi,key⟩ := numbered m.cap (by arith)
  obtain ⟨_,_,_,occ,_⟩ := loc_info ((eq.cap i hi).mp key)
  rw [emp] at occ
  contradiction

theorem takenFields (h : Aligned r x n v) (ok : allowed n.p k t=true)
    (eq : Matched n m k t) {z : Kind} {c : Side}
    (occ : n.p.board (victim n.p k t)=some (c,z)) :
    let s := victim n.p k t
    s ∈ squares ∧ m.cap=Memo.number (n.l s).origin ∧ m.cap<32 ∧
      x.b.pos m.cap=index s ∧ x.b.kind m.cap=pieceIndex z := by
  have hs : victim n.p k t∈squares := by
    unfold victim
    split
    · exact (ep_facts ok (by assumption)).2.2.2.1
    · exact (moveData ok).2.1
  have mem := indexKnown h.book.valid occ
  have loc := loc_at (n:=n) h.book.valid hs occ rfl
  have key := (eq.cap _ mem).mpr loc
  exact ⟨hs,key,key.symm ▸ Memo.number_lt _ mem,fieldsAt h hs occ key⟩

#print axioms takenFields
end BitSearch.Correct.Physical
