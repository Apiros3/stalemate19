import Stalemate.Generation.Filters.PostPipeline
/-! The linked victim uses a specific White origin, including the White
rook's post-castling reference square. The wall mask is restricted to
stationary units and each missing origin sees exactly that mask. -/
namespace Chess.Post.Match.Proof
open Ledger Kind Cpp Cpp.Survivor Endpoint Generator.Cpp Reconstruct
noncomputable section
variable {p q : Pos} {l r out : Labels} {s t i : Sq} {k z : Kind}
  {m : Move} {ms : List Move} {row : Raw} {cs rem : Option Bool} {n : Nat}
  {st : GState} {sub : List Sq} {b : Sq → Option Sq}

open Cpp.Deaths Groups
attribute [local irreducible] levels

def rowWall (row : Raw) := Victim.stationary (rowTargets row) (getF row 17)

def barriers (row : Raw) (a u : Sq) := decide (a≠u) && rowWall row u

def lanes (row : Raw) := build (modeOf row) (barriers row)

theorem walls_equal (pr : Printed n st sub cs q out row) (v : Ledger.Valid 5 q.board out) :
    rowWall row = Victim.stationary (actual q out) (getF row 17) := by
  funext x
  by_cases mem : x∈origins
  · have same := view pr v mem
    unfold rowWall Victim.stationary
    cases a : rowTargets row x <;> cases b : actual q out x <;>
      simp only [a,b,Option.map_none,Option.map_some,Option.some.injEq,silhouette,
        Prod.mk.injEq,decide_eq_decide] at same <;> try contradiction
    · rfl
    · have hh := Prod.mk.inj (Option.some.inj same)
      simp only [silhouette] at hh
      simp [hh.1,hh.2]
  · simp [rowWall,Victim.stationary,mem]

theorem screens (pr : Printed n st sub cs q out row) (v : Ledger.Valid 5 q.board out)
    (stay : Cpp.Static (Victim.surface cs q out (getF row 17)) q out)
    (tr : Trace 5 p l ms q out) (g : Ledger.Valid 5 p.board l)
    (clean : Pristine p l) : Blocked (lanes row) rem p l := by
  intro a z _ _ u hu obstacle
  change barriers row (l a).origin u=true at obstacle
  obtain ⟨ne,wall⟩ := (Bool.and_eq_true ..).mp obstacle
  rw [walls_equal pr v] at wall
  obtain ⟨y,h,id,_⟩ := (static_history stay tr g clean).1 u hu wall
  exact ⟨y,h,by rw [id]; exact Ne.symm (of_decide_eq_true ne)⟩

theorem full_mask (pr : Printed n st sub cs q out row) (v : Ledger.Valid 5 q.board out)
    (_mem : i∈origins) (gone : actual q out i=none) (x : Sq) :
    linked row x i =
      if i.2=1 then min 6 ((lanes row).reach i x) else (lanes row).reach i x := by
  have noWall : rowWall row i=false := by
    rw [walls_equal pr v]; simp [Victim.stationary,gone]
  have same (u : Sq) : barriers row i u=rowWall row u := by
    by_cases h : i=u
    · subst u; simp [barriers,noWall]
    · simp [barriers,h]
  have ec : edgeOK (barriers row) i=edgeOK (fun _ => rowWall row) i := by
    funext s t; simp only [edgeOK,same]
  simp only [linked,lanes,Deaths.Table.reach,build,ec,rowWall]

def Covered (row : Raw) (p : Pos) (l : Labels) (k : Kind) (m : Move) :=
  p.turn=black → ∀ z, p.board (victim p k m)=some (white,z) →
    linked row m.dst (l (victim p k m)).origin ≤ (l (victim p k m)).paid

theorem covered (pr : Printed n st sub cs q out row) (v : Ledger.Valid 5 q.board out)
    (g : Ledger.Valid 5 p.board l) (clean : Pristine p l)
    (ok : allowed p k m=true) (tail : Plans rem (after p k m) (record 5 p l k m) ms q out)
    (kept : actual q out (4,0)≠none)
    (track : Tracks (lanes row) (earlier p k m rem) p l) (ep : EnPassant p l)
    (budget : Limit (actual q out) 9 p l (m::ms)) :
    Covered row p l k m := by
  intro side z occ
  have event : (Groups.arrival p l k m).hit=some (l (victim p k m)).origin := by
    simp [Groups.arrival,occ]
  have ag : Agrees (actual q out) q out := fun _ _ => rfl
  have gone := Groups.taken_missing ok side g event tail.trace ag.ends
  have mem := in_origins g occ
  have no := victim_free g clean ok side occ tail.permitted kept gone
  rw [show earlier p k m rem=rem from by simp [earlier,side,white,black]] at track
  have low := track _ _ occ no
  have room := budget _ _ occ gone
  rw [full_mask pr v mem gone]
  by_cases special : takeEP p k m=true
  · obtain ⟨rt,rs,token⟩ := direct_ep ok side special
    obtain ⟨id,paid⟩ := ep _ side token
    rw [victim,if_pos special,rs,id]
    simp [Deaths.Table.reach,distance,pawnTravel,rt,deltaCoord]
    omega
  · have normal : victim p k m=m.dst := by rw [victim,if_neg special]
    rw [←normal]
    rcases (birth_row mem).2 with rank|rank
    · have cost := low.2 rank (by omega)
      rw [Deaths.Table.reach,if_neg (by omega),if_neg (by omega)]
      omega
    · have cost := (low.1 rank).1
      rw [Deaths.Table.reach,if_pos rank,if_pos rank]
      omega

inductive Bounds (row : Raw) : Pos → Labels → List Move → Prop where
  | nil {p l} : Bounds row p l []
  | cons {p l k m ms} (ok : allowed p k m=true)
      (paid : Covered row p l k m)
      (tail : Bounds row (after p k m) (record 5 p l k m) ms) :
      Bounds row p l (m::ms)

theorem history_of_links (pr : Printed n st sub cs q out row) (v : Ledger.Valid 5 q.board out)
    (stay : Cpp.Static (Victim.surface cs q out (getF row 17)) q out)
    (pl : Plans rem p l ms q out) (g : Ledger.Valid 5 p.board l) (clean : Pristine p l)
    (kept : actual q out (4,0)≠none)
    (track : Tracks (lanes row) rem p l) (align : Aligned (lanes row) rem)
    (ep : EnPassant p l) (budget : Limit (actual q out) 9 p l ms) :
    Bounds row p l ms := by
  induction pl with
  | nil => exact .nil
  | @cons p q l out m ms k rem ok tail ih =>
    have block := screens (rem:=earlier p k m rem) pr v stay (Trace.cons ok tail.trace) g clean
    exact .cons ok (covered pr v g clean ok tail kept track ep budget)
      (ih pr v stay (valid_step g ok) (pristine_step clean ok) kept
        (track.step (built _ _) g clean ok align block)
        (align.next ok tail.permitted) (ep_next g ok) (budget.step ok kept clean))

theorem all_links (size : n=17 ∨ n=18) (pl : Plans cs (startAt n) birth ms q out)
    (len : 2≤ms.length) (lim : ms.length≤n) (h : ThroughPlans q out cs st sub)
    (pr : Printed n st sub cs q out row) : Bounds row (startAt n) birth ms := by
  have v := h.actual.ok.valid
  have term := h.actual.mate
  have ag : Agrees (actual q out) q out := fun _ _ => rfl
  have key := ag.loc v (term.bounds white) (term.royals white)
  rw [royal_origin v term] at key
  have kept : actual q out (4,0)≠none := by rw [key]; simp
  have named : AllNamed (actual q out) q out := by
    intro t ht z own
    rw [ag.loc v ht own]; simp
  have budget := pl.labor_budget (initial_valid _) term.whiteTurn (actual q out)
  rw [labor_zero,labor_final named] at budget
  have cost := Keys.spend_le v h.share
  have mode : cs=(lanes row).mode := pr.mode.symm
  refine history_of_links pr v (Victim.wall_static size pl len lim h pr) pl
    (initial_valid 5) pristine_start kept ?_ (.inr mode) ?_ ?_
  · rw [mode]
    exact start_tracks (built _ _) (initial_valid 5) rfl
  · intro _ _ ep; contradiction
  · intro _ _ _ _
    change 0 + sumConsumes (actual q out) (startAt n) birth ms ≤ 9
    omega

#print axioms all_links
end
end Chess.Post.Match.Proof

