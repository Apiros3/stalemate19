import Stalemate.Bitboard.Simulation.ProbePath
import Stalemate.Bitboard.Identity.IdentityFlags
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000
variable {r : Chess.Cpp.Config} {x y : Frame} {n : Node} {v : Victim} {ex sp : Nat}
  {k : Kind} {cfg : Config} {t : Chess.Move} {m : BitSearch.Move} {tests : Chess.Groups.Tests}
  (geo : Site.grid cfg.g=true) (king : r.tg (4,0)≠none)
  (step : Changes cfg r)

include geo king step

theorem preserve (before : History cfg r x n) (h : Aligned r x n v)
    (br : Chess.Cpp.inspect r n = .branch ex sp tests)
    (member : t∈Chess.Cpp.children r n ex sp tests)
    (corr : Corresponds cfg x n ex sp y t) : StateRel cfg r y (child r n t) := by
  obtain ⟨m,issue,made,matched⟩ := corr
  have ok := child_allowed member
  have color : x.c=0 ∨ x.c=1 := by rw [h.color];split <;> simp
  have safe := h.whole.safe color geo issue
  obtain ⟨board,turn,w,a,p,d,s⟩ := step x y n v ex sp tests m t before h br member ok issue safe made matched
  have next := h.book.step ok king (liveTime br)
  refine ⟨.push before br member issue made matched,_,next,?_,?_,?_,w,a,p,d,s⟩
  · rw [board,turn];exact h.whole.update color geo issue _
  · rw [board]
    exact ⟨position h ok safe matched _,type_after h ok safe matched _,bounded_after h safe _,
      debit h ok safe matched,h.flagStep ok safe matched _,h.epStep ok safe matched _⟩
  · rw [turn,h.color];cases side : n.p.turn <;> simp [child,Chess.Cpp.advance,after,side]

theorem direct (rates : Rates cfg r.tg) (head : Header cfg r)
    (round : Round cfg r) : Direct ⟨cfg,false,0⟩ r (StateRel cfg r) := by
  constructor
  · rintro x n ⟨_,v,h⟩
    exact aligned_scalar h head rates
  · rintro x n ⟨prior,v,h⟩ s w d a z _
    have gate := round _ _ _ prior h s w d a z
    unfold Fits
    cases br : Chess.Cpp.inspect r n with
    | reject => rw [br] at gate;exact gate
    | success => rw [br] at gate;exact gate
    | branch ex sp t =>
      rw [br] at gate
      obtain ⟨src,dst,go,pairs⟩ := gate
      exact ⟨src,dst,go,transfer_pairs pairs (fun _ _ mem corr =>
        preserve geo king step prior h br mem corr)⟩

omit geo king step in
theorem beginState (head : Header cfg r) (c : Side) {w a : Nat} (hw : w≤9) (ha : a≤9) :
    Begin cfg r (StateRel cfg r) c w a :=
  ⟨.start c w a hw ha,start_rel head c (by omega) (by omega)⟩

theorem ready (rates : Rates cfg r.tg) (head : Header cfg r)
    (round : Round cfg r) (pl : Nat) : Ready cfg r pl := by
  refine ⟨StateRel cfg r,direct geo king step rates head round,?_⟩
  split
  · exact ⟨beginState head _ (by decide) (by decide),fun x n h => image_bytes _ x n h.2⟩
  · exact ⟨beginState head _ (by decide) (by decide),beginState head _ (by decide) (by decide)⟩

#print axioms ready
end BitSearch.Correct.Physical
