import Stalemate.Search.Memo.MemoRun

/-! The victim[] counter tracks the ordinary moves of live White
    identities marked for removal. In a game leading to the stated target,
    the king is always retained. Castling does not charge the rook. -/
namespace Chess.Cpp.MemoDFS
open Ledger Kind Groups

abbrev Victim := Sq → Nat

def tick (r : Config) (n : Node) (v : Victim) (k : Kind) (m : Move) : Victim :=
  fun i => v i + if i=(n.l m.src).origin then consumes r.tg n.p n.l k m else 0

def validEP : Option Sq → Prop
  | none => True
  | some s => s ∈ squares ∧ 0 < index s

structure Recorded (r : Config) (n : Node) (v : Victim) : Prop extends Good r n where
  clock : n.a < 16 ∧ n.w < 16
  budget : ∀ i, v i + n.w < 16
  charges : ∀ s z, n.p.board s=some (white,z) → v (n.l s).origin=tally r n s white
  ep : validEP n.p.ep

variable {r : Config} {n u : Node} {v : Victim} {m : Move} {k z : Kind} {s : Sq}

theorem recorded_root (r : Config) (c : Side) {w a : Nat} (delta : Nat)
    (hw : w<16) (ha : a<16) : Recorded r (root r c w a delta) (fun _ => 0) := by
  refine ⟨good_root r c w a delta,⟨ha,Nat.lt_of_le_of_lt (Nat.sub_le _ _) hw⟩,?_,?_,trivial⟩
  · intro i; simp only [root]; arith
  · intro s z occ; simp [tally,root,birth]

private theorem moved_from (ok : allowed n.p k m=true) :
    n.p.board m.src=some (n.p.turn,k) := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1.1.1.1.2

theorem Recorded.charged (h : Recorded r n v) (ok : allowed n.p k m=true)
    (keepKing : r.tg (4,0) ≠ none)
    (occ : (after n.p k m).board s=some (white,z)) :
    tick r n v k m (record 5 n.p n.l k m s).origin =
      tally r (advance r n k m) s white := by
  have src := moved_from ok
  rcases occupied_record (roof:=5) (l:=n.l) ok occ with
    ⟨seen,ne,_,eq⟩|⟨_,own,eq⟩|⟨cast,_,own,eq⟩
  · have no : (n.l s).origin≠(n.l m.src).origin :=
      fun e => ne (h.valid.distinct _ _ _ _ seen src e)
    simpa [advance,tick,eq,no,tally] using h.charges _ _ seen
  · have side : n.p.turn=white := (Prod.mk.inj own).1.symm
    rw [side] at src
    have no : isCastle k m=true → r.tg (n.l m.src).origin ≠ none := by
      intro cast
      rw [(castle_info ok cast).1] at src
      rw [king_identity h.valid src]
      exact keepKing
    by_cases cast : isCastle k m=true
    · simp [advance,tick,eq,h.charges _ _ src,tally,Label.add,consumes,side,cast,
        Option.isNone_iff_eq_none,no cast]
    · simp [advance,tick,eq,h.charges _ _ src,tally,Label.add,consumes,side,cast,white]
      split <;> rfl
  · obtain ⟨_,source,_,rookHere,_⟩ := castle_info ok cast
    have no : (n.l (corner n.p.turn (short m))).origin≠(n.l m.src).origin := by
      intro same
      have tie := h.valid.distinct _ _ _ _ rookHere src same
      rw [source] at tie
      simp [corner] at tie; split at tie <;> contradiction
    have side : n.p.turn=white := (Prod.mk.inj own).1.symm
    have old : n.p.board (corner n.p.turn (short m))=some (white,rook) := by
      rw [rookHere,side]
    simpa [tick,eq,no,Label.add,advance,tally] using h.charges _ _ old

theorem Recorded.step (h : Recorded r n v) (ok : allowed n.p (asKind n.p m.src) m=true)
    (keepKing : r.tg (4,0) ≠ none) (tim : timeLeft n=true) :
    Recorded r (child r n m) (tick r n v (asKind n.p m.src) m) := by
  refine ⟨h.toGood.step ok,?_,?_,fun _ _ occ => h.charged ok keepKing occ,?_⟩
  · have c := h.clock
    cases side : n.p.turn <;> simp [child,advance,side] <;> arith
  · intro i
    have c := h.budget i
    cases side : n.p.turn <;> simp [tick,child,advance,side,consumes,timeLeft] at tim ⊢
    · exact c
    · split <;> (try split) <;> arith
  · simp only [child,advance,after]
    split
    · simp only [allowed,Bool.and_eq_true,inside,decide_eq_true_eq] at ok
      have x := ok.1.1.1.1.1.1.1
      cases n.p.turn <;> simp [validEP,front,index,mem_squares,x] <;> arith
    · exact trivial

#print axioms Recorded.step
end Chess.Cpp.MemoDFS
