import Stalemate.Bitboard.Attacks.StrikeMatch
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast Flags
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {r : Chess.Cpp.Config} {x : Frame} {n : Node} {v : Victim}
  {m : BitSearch.Move} {t : Chess.Move} {k : Kind} {s : Sq}
variable (h : Aligned r x n v) (pre : provisional n.p k t=true)
  (eq : Matched n m k t) (safe : Site.Safe x.b m x.c) (pay : Nat)
include h pre eq safe

theorem Aligned.clearCapture (hs : s∈squares) (out : s≠t.src) (off : s≠t.dst) :
    manAt (x.b.make m pay) ((Site.hit x.b m).who (index s)) =
      if takeEP n.p k t ∧ s=(t.dst.1,t.src.2) then none else n.p.board s := by
  have unaltered : manAt (x.b.make m pay) (x.b.who (index s))=n.p.board s := by
    rw [←h.man hs,preservedMan safe pay]
    intro e
    have pos := (h.approach pre eq).1
    have inverse := h.whole.ok.there _ (square_index_bound hs)
      (by simp only [Site.line,←e];exact safe.mover)
    change x.b.pos (x.b.who (index s))=index s at inverse
    rw [←e,pos] at inverse
    exact out (square_index_unique hs (prefields pre).1 inverse.symm)
  unfold Site.hit
  split
  · next taken =>
    dsimp only [Site.Line.remove,Site.line]
    rw [h.victimPos eq taken]
    by_cases ep : takeEP n.p k t=true
    · have occupied := (preEP pre ep).1
      have inside := h.onBoard occupied
      rw [victim,if_pos ep]
      by_cases there : s=(t.dst.1,t.src.2)
      · rw [if_pos (congrArg index there.symm),if_pos ⟨ep,there⟩];rfl
      · rw [if_neg (fun q => there (square_index_unique hs inside q.symm)),unaltered,
          if_neg (fun q => there q.2)]
    · have away : index t.dst≠index s := fun e =>
        off (square_index_unique hs (prefields pre).2.1 e.symm)
      rw [victim,if_neg ep,if_neg away,unaltered,if_neg (fun q => ep q.1)]
  · next notTaken =>
    have no : ¬takeEP n.p k t=true := fun ep => notTaken (h.knownEP pre eq ep)
    rw [if_neg (fun q => no q.1)]
    exact unaltered

def foot (p : Pos) (k : Kind) (t : Chess.Move) :=
  let step := Chess.shift p.board t.src t.dst (p.turn,if promotes p.turn k t.dst then t.promote else k)
  if takeEP p k t then (fun s => if s=(t.dst.1,t.src.2) then none else step s) else step

theorem Aligned.nextMan (hs : s∈squares) :
    manAt (x.b.make m pay) ((Site.next x.b m).who (index s)) = foot n.p k t s := by
  obtain ⟨src,dst,_,_⟩ := prefields pre
  have pos := (h.approach pre eq).1
  dsimp only [Site.next,Site.Line.shift,Site.Line.put,Site.Line.remove]
  rw [safe.hitPos,pos,eq.dest]
  by_cases atDst : s=t.dst
  · rw [if_pos (congrArg index atDst.symm),h.promoted pre eq safe pay]
    by_cases ep : takeEP n.p k t=true
    · have ne := Ne.symm (preEP pre ep).2
      simp [foot,ep,atDst,ne,Chess.shift]
    · simp [foot,ep,atDst,Chess.shift]
  · have apart : index t.dst≠index s := fun q => atDst (square_index_unique hs dst q.symm)
    rw [if_neg apart]
    by_cases atSrc : s=t.src
    · rw [if_pos (congrArg index atSrc.symm),show manAt (x.b.make m pay) 32=none from rfl]
      cases ep : takeEP n.p k t <;> simp [foot,Chess.shift,ep,atDst,atSrc,show t.src≠t.dst by simpa [atSrc] using atDst]
    · have ne : index t.src≠index s := fun q => atSrc (square_index_unique hs src q.symm)
      rw [if_neg ne,h.clearCapture pre eq safe pay hs atSrc atDst]
      cases ep : takeEP n.p k t <;> simp [foot,Chess.shift,ep,atSrc,atDst]

theorem Aligned.afterMan (hs : s∈squares) :
    manAt (x.b.make m pay) ((x.b.make m pay).who (index s)) = (Chess.after n.p k t).board s := by
  rw [safe.who pay (square_index_bound hs),Site.last]
  by_cases joint : isCastle k t=true
  · obtain ⟨fort,rook,finish,occ⟩ := h.fortIndex pre eq joint
    have noEp : takeEP n.p k t=false := by simp [takeEP,(preCastle pre joint).1]
    rw [if_pos fort]
    dsimp only [Site.Line.shift,Site.Line.put,Site.Line.remove]
    rw [safe.rookPos fort,rook,finish]
    have cornerIn : corner n.p.turn (short t)∈squares := h.onBoard (preCastle pre joint).2.2.2
    have passIn : transit n.p.turn (short t)∈squares := by cases n.p.turn <;> cases short t <;> decide
    simp only [Chess.after,if_pos joint]
    by_cases pass : s=transit n.p.turn (short t)
    · rw [if_pos (congrArg index pass.symm),preservedMan safe pay (safe.rook fort).1,occ]
      simp only [Chess.shift,if_pos pass]
    · rw [if_neg (fun q => pass (square_index_unique hs passIn q.symm))]
      by_cases cornerSq : s=corner n.p.turn (short t)
      · rw [if_pos (congrArg index cornerSq.symm)]
        simp only [Chess.shift,if_neg pass,if_pos cornerSq];rfl
      · rw [if_neg (fun q => cornerSq (square_index_unique hs cornerIn q.symm)),
            h.nextMan pre eq safe pay hs]
        simp only [Chess.shift,if_neg pass,if_neg cornerSq,foot,noEp,Bool.false_eq_true,if_false]
  · rw [if_neg (eq.noCastle joint),h.nextMan pre eq safe pay hs]
    simp [foot,Chess.after,joint]

#print axioms Aligned.afterMan
end BitSearch.Correct.Physical
