import Stalemate.Search.Reference.SearchDepth
import Stalemate.Search.Reference.SearchPrices
import Stalemate.Search.Reference.SearchVictims
import Stalemate.Search.Reference.SearchOffer
import Stalemate.Bounds.Groups.GroupSound
import Stalemate.Search.Reference.GroupCombine

/-! The completeness direction for the reference search. Endpoint hypotheses describe
    the record selected by the generator. No hypothesis states that the search,
    its child filter or a prefix budget test succeeds. -/
namespace Chess.Cpp
open Ledger Kind Groups

structure Fits (r : Config) (q : Pos) (out : Labels) : Prop where
  turn : q.turn=white
  st : stale q=true
  ends : EndsAt r.tg q out
  named : AllNamed r.tg q out
  kingLive : r.tg (4,0) ≠ none
  size : (live q).length + deaths r = 16
  count : (live q).length = r.homeSq.length
  homes : HomeAt q r.homeSq
  nb : r.block.Nodup
  blocks : BlocksAt q r.block
  pins : ∃ pins, r.groups=fromMasks (q.royal white) r.homeSq r.block pins ∧
    pins.Nodup ∧ pins ⊆ r.homeSq ∧ PinsAt q pins

/-- Numerical interface to the table builder. Only one price per task and
    the evaluated potential are required. The predecessor search and the
    assignment solver need not be trusted if these conditions are checked. -/
structure Tariffs (r : Config) (f : Surface) where
  groupPrice : Group → Nat
  keys : List OfferKey
  offerPrice : OfferKey → Nat
  nd : keys.Nodup
  due : ∀ x ∈ keys, OfferDue r x
  rates : Rates r f
  base : r.pot.base + bank r start birth ≤
    ((r.groups.map groupPrice).sum:Int) + (keys.map offerPrice).sum
  blocker : ∀ g ∈ r.groups, ∀ s ∈ g.opt, ∀ z : Kind,
    (g.kind=none ∨ g.kind=some z ∨ z=queen) → groupPrice g ≤ r.pot.val z s
  offering : ∀ x ∈ keys, ∀ k s, OfferAt r x k s → offerPrice x ≤ r.pot.val k s

variable {r : Config} {f : Surface} {n : Node} {q : Pos} {out : Labels}
  {ms : List Move} {c : Side} {w a delta : Nat}

theorem Tariffs.fund (fees : Tariffs r f) (goal : Fits r q out)
    (pl : Plans r.castle {start with turn:=c} birth ms q out) :
    Priced r {start with turn:=c} birth ms q out := by
  obtain ⟨pins,eq,np,subset,pinned⟩ := goal.pins
  have apart : r.groups.Pairwise disjoint := by
    rw [eq]; exact groups_apart goal.nb np subset
  have finishedAll : Finished q r.groups := by
    rw [eq]; exact finished goal.turn goal.homes goal.blocks pinned
  have v := (history pl.trace (initial_valid _) goal.turn).1
  have assign := group_assignment (out:=out) fees.groupPrice v apart finishedAll fees.blocker
  obtain ⟨us,credits,offers⟩ := offer_funded pl (initial_valid _) rfl goal.ends
    fees.nd fees.due fees.offerPrice fees.offering
  exact Priced.combine fees.base assign offers credits

theorem no_tail {pending : Option Bool} {p : Pos} {l : Labels}
    (pl : Plans pending p l [] q out) : pending=none ∧ p=q ∧ l=out := by
  cases pl; exact ⟨rfl,rfl,rfl⟩

theorem solve_complete
    (goal : Fits r q out) (rates : Rates r f)
    (pl : Plans n.pending n.p n.l ms q out)
    (good : Valid 5 n.p.board n.l) (clean : Pristine n.p n.l)
    (path : Corridor f n.p n.l ms) (cash : Solvent r n ms q out)
    (room : (sumConsumes r.tg n.p n.l ms : Int) ≤ n.doomed)
    (wc : ms.length/2 ≤ n.w) (ac : (ms.length+1)/2 ≤ n.a)
    {fuel : Nat} (enough : ms.length ≤ fuel) :
    (solve r fuel n).found=true := by
  induction ms generalizing n fuel with
  | nil =>
    obtain ⟨nz,e⟩ := no_tail pl
    have cr := prefix_nonnegative rates path cash pl.trace good goal.turn wc ac
    refine solve_last cr (by omega) ?_ ?_ ((congrArg Pos.turn e.1).trans goal.turn) (e.1.symm ▸ goal.st)
    · rw [dNeed,nz,e.1,e.2]; exact goal.ends.need_zero
    · rw [owed,e.1,goal.count,Nat.sub_self]
  | cons m ms ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have tr := pl.trace
      have cr := prefix_nonnegative rates path cash tr good goal.turn wc ac
      have travel : dNeed r n + sumConsumes r.tg n.p n.l (m::ms) ≤ n.w :=
        Nat.le_trans (pl.need_spare good clean goal.ends goal.turn) wc
      have budget : sumConsumes r.tg n.p n.l (m::ms) ≤ spare n (dNeed r n) := by
        unfold spare; omega
      have cap := owed_le (r:=r) (n:=n) tr good goal.turn goal.count ac
      obtain ⟨pins,cfg,np,subset,pinned⟩ := goal.pins
      have gm := mask_sound (n:=n) (r:=r) pl good clean goal.ends goal.turn goal.kingLive
        goal.nb cfg np subset goal.homes goal.blocks pinned ac
        (owed_exact tr goal.count) budget
      cases tr with
      | @cons _ _ _ _ _ _ k ok rest =>
        obtain ⟨tim,w',a'⟩ := clock_bound (n:=n) ok rest good goal.turn r wc ac
        have safe := pl.guards (doomed:=n.doomed.toNat) ok good clean goal.ends goal.turn (by omega)
        have pl' := pl.advance ok
        have clean' := pristine_step (roof:=5) clean ok
        have good' := valid_step good ok
        have path' := (path.step ok).2
        have cash' := cash.step ok tim
        have room' : (sumConsumes r.tg (advance r n k m).p (advance r n k m).l ms : Int) ≤
            (advance r n k m).doomed := by
          rw [sumConsumes_cons _ _ _ ok] at room
          simp only [advance]
          omega
        have cr' := prefix_nonnegative rates path' cash' rest good' goal.turn w' a'
        have recOK := ih pl' good' clean' path' cash' room' w' a' (Nat.le_of_succ_le_succ enough)
        have ex : (m::ms).length/2 - need r.tg n.p n.l n.pending ≤ n.w-dNeed r n :=
          Nat.sub_le_sub_right wc _
        have larger := step_mono (t:=spare n (dNeed r n)) ex (by unfold spare; omega) safe
        exact solve_step ok cr (by omega) (by omega) cap tim gm.1 (gm.2 m rfl)
          larger.1 larger.2 cr' recOK

theorem search_complete
    (goal : Fits r q out) (fees : Tariffs r f)
    (pl : Plans r.castle {start with turn:=c} birth ms q out)
    (path : Corridor f {start with turn:=c} birth ms)
    (spent : (w-delta:Nat) ≤ mass 5 .labor q.board out + (r.extra-delta))
    (wc : ms.length/2 ≤ w-delta) (ac : (ms.length+1)/2 ≤ a) :
    (search r (root r c w a delta)).found=true := by
  have good : Valid 5 ({start with turn:=c} : Pos).board birth := initial_valid 5
  have clean : Pristine {start with turn:=c} birth := pristine_start
  have cash := solvent_root (a:=a) (fees.fund goal pl) goal.size spent
  have room := pl.victim_bound (a:=a) goal.turn goal.named wc spent
  have fuel : ms.length ≤ (root r c w a delta).rank := by
    simp only [Node.rank,root]; omega
  exact solve_complete goal fees.rates pl good clean path cash room wc ac fuel

/-- The two negative batches. Black starts the normalized odd games.
    The 17-ply call also tries a White-first game if needed. -/
theorem run17_complete (goal : Fits r q out) (fees : Tariffs r f)
    (pl : Plans r.castle {start with turn:=black} birth ms q out)
    (path : Corridor f {start with turn:=black} birth ms)
    (spent : 8 ≤ mass 5 .labor q.board out + r.extra)
    (len : ms.length ≤ 17) :
    (run r 17).found=true := by
  have h := search_complete (w:=8) (a:=9) (delta:=0) goal fees pl path
    (by simpa using spent) (by omega) (by omega)
  simp [run,orElseRun,h]

theorem run18_complete (goal : Fits r q out) (fees : Tariffs r f)
    (pl : Plans r.castle start birth ms q out)
    (path : Corridor f start birth ms)
    (spent : 9 ≤ mass 5 .labor q.board out + r.extra)
    (len : ms.length ≤ 18) :
    (run r 18).found=true := by
  exact search_complete (c:=white) (w:=9) (a:=9) (delta:=0) goal fees pl path
    (by simpa using spent) (by omega) (by omega)

#print axioms solve_complete
#print axioms run17_complete
#print axioms run18_complete
end Chess.Cpp
