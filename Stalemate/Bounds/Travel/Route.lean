import Stalemate.Bounds.Travel.RoutePawn
import Stalemate.Bounds.Travel.RouteCount

/-! An order-independent destination constraint for the 19-ply witness.
    A different game can have a different list of required destinations. -/
namespace Chess.Route
open Kind

def Locked (p : Pos) := p.board (3,1)=some (white,pawn)
def AtHome (p : Pos) := ∀ s, p.board s=some (white,queen) → s=(3,0)

theorem start_home : AtHome start := by
  rintro ⟨x,y⟩ occ
  have file : x < 8 := by
    by_cases ge : x ≥ 8
    · simp [start,ge] at occ
    · omega
  simp only [start,show ¬ x ≥ 8 by omega,if_false] at occ
  split at occ <;> simp [white,black,baseKind] at occ
  repeat first | split at occ | contradiction | simp_all | omega

theorem d2_persist {p : Pos} {m : Move} {k : Kind}
    (res : restricted p m) (endP : Locked (after p k m)) : Locked p := by
  rcases new_piece endP with before|⟨turn,eq,_⟩|⟨_,_,bad⟩
  · exact before
  · have x := res turn.symm
    rw [←eq] at x
    exact (show ¬ (3,1) ∈ targets by decide) x |>.elim
  · contradiction

theorem inaccessible {p : Pos} {t : Sq} (h : Locked p) (mem : allowedDst t) :
    attacks p.board white queen (3,0) t ≠ true := by
  intro attack
  simp only [attacks,Bool.and_eq_true] at attack
  have geom := attack.2.1
  have ray : between (3,0) t (3,1) = true := by
    simp only [allowedDst,targets,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | decide | exact (show ¬ _ by decide) geom |>.elim
  have empty := (clear_iff ..).mp attack.2.2 (3,1) (by decide) ray
  unfold Locked at h; rw [h] at empty; contradiction

theorem still_home {p : Pos} {m : Move} {k : Kind}
    (prior : PawnSites p) (lock : Locked p) (before : AtHome p)
    (res : restricted p m) (ok : allowed p k m=true) : AtHome (after p k m) := by
  intro s atS
  rcases new_piece atS with old|⟨side,_,kind⟩|⟨_,_,bad⟩
  · exact before s old
  · have eq := side.symm
    rw [pawn_no_promotion prior eq ok,if_neg (by decide : ¬false=true)] at kind
    subst k
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
    have origin := ok.1.1.1.1.2
    rw [eq] at origin
    have home := before _ origin
    have att := ok.1.2
    simp only [pseudo,Kind.noConfusion,isCastle,decide_false,Bool.false_and,Bool.false_eq_true,
      if_false,eq,home] at att
    exact (inaccessible lock (res eq) att).elim
  · contradiction

theorem restricted_game {p q : Pos} {ms : List Move} (sites : PawnSites p)
    (run : play p ms=some q) (lock : Locked q)
    (within : ∀ s ∈ visits p.turn ms, s ∈ targets) : Locked p ∧ (AtHome p → AtHome q) := by
  induction ms generalizing p with
  | nil => simp [play] at run; subst q; exact ⟨lock,id⟩
  | cons m ms ih =>
    cases step : move? p m with
    | none => simp [play,step] at run
    | some r =>
      simp only [play,step,Option.bind_some] at run
      obtain ⟨k,ok,rfl⟩ := step_iff.mp step
      have now : restricted p m := by
        intro t; apply within; simp [visits,t]
      have rest : ∀ s ∈ visits (after p k m).turn ms, s ∈ targets := by
        intro s mem; apply within
        change s ∈ visits (!p.turn) ms at mem
        rw [visits]; split <;> simp [mem]
      obtain ⟨back,later⟩ := ih (pawnSites_step sites now ok) run rest
      have early := d2_persist now back
      exact ⟨early,fun hq => later (still_home sites early hq now ok)⟩

/-- No order of these destinations can save the extra queen move. The
    lower bound even applies when the endpoint is not a stalemate. -/
theorem needs_nineteen {ms : List Move} {q : Pos} (run : play start ms=some q)
    (cover : ∀ t ∈ targets, t ∈ visits white ms) (lock : Locked q)
    (atE6 : q.board (4,5)=some (white,queen)) : 19 ≤ ms.length := by
  by_cases small : ms.length ≤ 18
  · have home := (restricted_game pawnSites_start run lock (all_restricted small cover)).2 start_home
    have bad := home (4,5) atE6
    contradiction
  · omega

def meets (q : Pos) : Bool :=
  decide (q.board (3,1)=some (white,pawn) ∧ q.board (4,5)=some (white,queen))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem end_fields : (play start loyd).map meets = some true := by decide +kernel

def InClass (n : Nat) : Prop :=
  ∃ (ms : List Move) (q : Pos), ms.length=n ∧ play start ms=some q ∧ stale q=true ∧
    (∀ t ∈ targets, t ∈ visits white ms) ∧ Locked q ∧ q.board (4,5)=some (white,queen)

/-- Exact minimum for this restricted class of games. -/
theorem restricted_minimum : InClass 19 ∧ ∀ n, InClass n → 19 ≤ n := by
  constructor
  · have f := end_fields
    have s := loyd_is_stalemate
    cases e : play start loyd with
    | none => simp [e] at f
    | some q =>
      simp [e,meets] at f
      exact ⟨loyd,q,rfl,e,by simpa [endsStale,e] using s,loyd_cover,f⟩
  · rintro n ⟨ms,q,rfl,game,_,cover,keep,att⟩
    exact needs_nineteen game cover keep att

#check needs_nineteen
#print axioms restricted_minimum
end Chess.Route
