import Stalemate.Search.Captures.DeathEdge
namespace Chess.Cpp.Deaths
open Ledger Kind Groups

variable {d : Table} {p q : Pos} {l out : Labels} {ms : List Move}
  {pending : Option Bool} {f : Surface} {tg : Targets} {room : Nat}

theorem corridor_suffix (h : Plans pending p l ms q out) (ends : EndsAt tg q out)
    (g : Valid 5 p.board l) (clean : Pristine p l)
    (traditional : Walls f p ms) (shields : Screens d pending p l ms)
    (geom : Geometry d) (rates : Writes f tg d room)
    (track : Tracks d pending p l) (align : Aligned d pending)
    (ep : EnPassant p l) (kept : tg (4,0)≠none)
    (budget : Limit tg room p l ms) (small : room ≤ 9) :
    Corridor f p l ms := by
  induction h with
  | nil => exact .nil
  | @cons p q l out m ms k rem ok tail ih =>
    obtain ⟨block,rest⟩ := shields.step ok tail.permitted
    have walls := traditional.step ok
    have moves := valid_step g ok
    refine .cons ok ?_ (ih ends moves (pristine_step clean ok) walls rest
      (track.step geom g clean ok align block) (align.next ok tail.permitted)
      (ep_next g ok) (budget.step ok kept clean))
    intro side
    have un : earlier p k m rem=rem := by simp [earlier,side,white,black]
    rw [un] at track block
    exact ⟨traditional.here,walls.here,capture_bound rates g clean ok side
      (tail.alive moves ends) tail.permitted kept track block ep budget small⟩

theorem corridor {c : Side}
    (h : Plans d.mode {start with turn:=c} birth ms q out)
    (ends : EndsAt tg q out) (kept : tg (4,0)≠none)
    (walls : Walls f {start with turn:=c} ms)
    (shields : Screens d d.mode {start with turn:=c} birth ms)
    (geom : Geometry d) (rates : Writes f tg d room)
    (budget : sumConsumes tg {start with turn:=c} birth ms ≤ room)
    (small : room ≤ 9) :
    Corridor f {start with turn:=c} birth ms := by
  have g : Valid 5 ({start with turn:=c} : Pos).board birth := initial_valid 5
  have clean : Pristine {start with turn:=c} birth := pristine_start
  refine corridor_suffix h ends g clean walls shields geom rates
    (start_tracks geom g rfl) (.inr rfl) ?_ kept ?_ small
  · intro _ _ ep
    contradiction
  · intro _ _ _ _
    simpa [birth] using budget

#print axioms corridor
end Chess.Cpp.Deaths
