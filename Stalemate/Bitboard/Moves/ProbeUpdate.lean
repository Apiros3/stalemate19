import Stalemate.Bitboard.Moves.ProbePrice
import Stalemate.Bitboard.Simulation.ProbePath
import Stalemate.Bitboard.Moves.ProbeAttempt
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x y : Frame} {n : Node} {v : Victim} {ex sp : Nat}
  {k : Kind} {cfg : Config} {t : Chess.Move} {m : BitSearch.Move}


theorem blackPrice (h : Aligned r x n v) (ok : allowed n.p k t=true)
    (eq : Matched n m k t) (bound : m.castle≤32)
    (weights : Weights cfg r) (side : n.p.turn=false)
    (debit : (if m.cap==32 then 2 else x.b.paid m.cap) = pay n k t) :
    nextB cfg x.b m x.slack = n.slack + change r n k t := by
  have src := (moveData ok).2.2.1
  have id := (eq.source _ (indexKnown h.book.valid src)).mpr rfl
  obtain ⟨pos,kind⟩ := fieldsAt h (moveData ok).1 src id
  have prom : (if m.pr==6 then x.b.kind m.id else m.pr) = pieceIndex (bornKind n.p k t) := by
    rw [kind,eq.promote,bornKind]
    cases promotes n.p.turn k t.dst <;> cases t.promote <;> rfl
  dsimp only [nextB]
  rw [h.slack,debit,prom,pos,kind,eq.dest,weights _ _ (moveData ok).1,weights _ _ (moveData ok).2.1]
  rw [change,side,if_neg (show ¬ (false = true) by decide),forward]
  cases cast : isCastle k t with
  | false =>
    rw [if_pos (beq_iff_eq.mpr ((fortEq h ok eq bound).mpr cast)),if_neg (by decide)]
    omega
  | true =>
    have info := castle_info ok cast
    have atRook := info.2.2.2.1
    have hs : corner n.p.turn (short t)∈squares := by cases n.p.turn <;> cases short t <;> decide
    have ht : transit n.p.turn (short t)∈squares := by cases n.p.turn <;> cases short t <;> decide
    have ri := (eq.fort _ (indexKnown h.book.valid atRook)).mpr ⟨cast,rfl⟩
    have rook := (fieldsAt h hs atRook ri).1
    have shift : rookTo (index t.dst)=index (transit n.p.turn (short t)) := by
      rw [info.2.2.1]; cases short t <;> cases n.p.turn <;> rfl
    have no : m.castle≠32 := fun e => Bool.noConfusion (cast.symm.trans ((fortEq h ok eq bound).mp e))
    rw [if_neg (mt beq_iff_eq.mp no),if_pos (rfl : true=true),rook,shift,show 0=pieceIndex .rook by rfl,weights _ _ hs,weights _ _ ht]
    omega

theorem matchedChanges (rates : Rates cfg r.tg) (weights : Weights cfg r) :
    Changes cfg r := by
  intro x y n v ex sp tests m t _ h _ _ ok issued _ made eq
  have side : x.c=0 ∨ x.c=1 := by rw [h.color]; split <;> simp
  obtain ⟨cap,cs⟩ := bounds h.whole side issued
  obtain ⟨b,p,d,s,missing⟩ := accepted made
  obtain ⟨c,w,a,_⟩ := turn_next made
  let k := asKind n.p t.src
  have same : nextPay cfg x.c m=consumes r.tg n.p n.l k t ∧
      slope cfg x m = n.slack + change r n k t := by
    cases turn : n.p.turn with
    | true =>
      obtain ⟨pay,tag⟩ := whiteTags h ok eq cs rates turn
      rw [slope,if_pos (by rw [h.color,turn]; rfl)]
      exact ⟨pay,whitePrice h ok eq cap weights turn tag⟩
    | false =>
      have col : x.c=1 := by rw [h.color,turn];rfl
      have debit := blackPay h ok eq cap rates turn (missing col)
      rw [slope,if_neg (by omega)]
      exact ⟨by simp [nextPay,col,consumes,turn],blackPrice h ok eq cs weights turn debit⟩
  rw [same.1] at b d
  rw [same.2] at s
  refine ⟨b,c,?_,?_,?_,?_,s⟩
  · rw [w,h.w,h.color]; cases turn : n.p.turn <;> simp [child,Chess.Cpp.advance,turn]
  · rw [a,h.a,h.color]; cases turn : n.p.turn <;> simp [child,Chess.Cpp.advance,turn]
  · have fort : (m.castle==32) = !(isCastle k t) := by
      apply Bool.eq_iff_iff.mpr
      simp [fortEq h ok eq cs,k]
    rw [p,fort,h.pend,h.color]
    change _ = (Chess.Cpp.remaining n.pending n.p k t).isSome
    cases turn : n.p.turn <;> cases cast : isCastle k t <;> simp [Chess.Cpp.remaining,turn,cast]
  · exact d.trans (by rw [h.dom];rfl)

#print axioms matchedChanges
end BitSearch.Correct.Physical
