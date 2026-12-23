import DeathResult

/-! The fixed mask selected by potential.h and bounds.cpp. An untargeted
    pawn promotion contributes no final pawn square. Returning home costs
    two, so a spare field below two fixes every ordinary home officer. -/
namespace Chess.Cpp.Victim
open Ledger Deaths Survivor Reconstruct Generator.Cpp Endpoint Kind
noncomputable section
open scoped Classical
attribute [local irreducible] levels prices

variable {cs : Option Bool} {q : Pos} {l : Labels} {ms : List Move}
    {n : Nat} {st : GState} {sub : List Sq} {row : Raw}
    {tg : Targets} {f : Surface} {d : Deaths.Table} {room : Nat}

def stationary (tg : Targets) (spare : Int) (a : Sq) : Bool :=
  decide (a ∈ origins) && (tg a).any fun t =>
    decide (t.square=a ∧ ((a.2=1 ∧ t.kind=pawn) ∨
      (a.2=0 ∧ spare<2 ∧ a≠(4,0) ∧ a≠(0,0) ∧ a≠(7,0))))

def surface (cs : Option Bool) (q : Pos) (l : Labels) (spare : Int) :=
  (result cs q l spare).surface (stationary (actual q l) spare)

theorem wall_static (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2 ≤ ms.length)
    (limit : ms.length ≤ n) (h : ThroughPlans q l cs st sub) (pr : Printed n st sub cs q l row) :
    Static (surface cs q l (getF row 17)) q l := by
  have ag : Agrees (actual q l) q l := fun _ _ => rfl
  intro a _ hit
  change stationary (actual q l) (getF row 17) a=true at hit
  obtain ⟨ha,loc⟩ := (Bool.and_eq_true ..).mp hit
  have mem := of_decide_eq_true ha
  cases found : actual q l a with
  | none => simp [found] at loc
  | some t =>
    obtain ⟨s,z⟩ := t
    rw [found] at loc
    simp only [Option.any_some,decide_eq_true_eq] at loc
    obtain ⟨rfl,choice⟩ := loc
    obtain ⟨_,occ,id⟩ := findWhite_info (ag.ends _ mem _ found)
    refine ⟨z,occ,id,?_⟩
    rcases choice with ⟨rank,rfl⟩|⟨rank,small,nk,nr,nl⟩
    · refine ⟨.inl (home_pawn_paid h.actual.ok.valid occ rank),?_⟩
      intro sh eq
      rw [eq] at rank
      contradiction
    · have free : involved cs s=false := by
        rcases cs with _|(_|_) <;> simp [involved,nk,nr,nl,corner,back,white]
      have ref := (original_ref free).1
      have cost := (original_ref free).2
      obtain ⟨b,pay,cap,_⟩ := affordable size pl len limit h pr
      unfold realMask at pay
      rw [charged_actual] at pay
      have still : (l s).paid=0 := by
        apply Classical.byContradiction
        intro nonzero
        have pos : 0<(l s).paid := by omega
        have ret : returnMask cs (actual q l) l s=true := by
          cases he : lane cs s <;>
            simp [returnMask,actualExtra,forcedHome,rank,he,ref,cost,pos,found]
        have positive : 0 < returnCount cs (actual q l) l :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨mem,ret⟩)
        omega
      exact ⟨.inl still,fun sh => by cases sh <;> assumption⟩

theorem corridor_ok (size : n=17 ∨ n=18)
    (pl : Plans cs (startAt n) birth ms q l) (len : 2 ≤ ms.length)
    (limit : ms.length ≤ n) (h : ThroughPlans q l cs st sub) (pr : Printed n st sub cs q l row) :
    Corridor (surface cs q l (getF row 17)) (startAt n) birth ms := by
  have valid := h.actual.ok.valid
  have term := h.actual.mate
  have ag : Agrees (actual q l) q l := fun _ _ => rfl
  have named : AllNamed (actual q l) q l := by
    intro x hx z here
    rw [ag.loc valid hx here]; simp
  have kept : actual q l (4,0)≠none := by
    have key := ag.loc valid (term.bounds white) (term.royals white)
    rw [royal_origin valid term] at key
    rw [key]; simp
  have fixed := (static_history (wall_static size pl len limit h pr)
    pl.trace (initial_valid _) pristine_start).2
  have reach : Geometry (actualGrid cs q l) := geom _ _ _
  have picks := chosen_home (d:=actualGrid cs q l) (c:=startSide n) pl ag.ends
    reach (homes_for_row valid ag)
  have rates := (result_ok size pl len limit h pr (stationary (actual q l) (getF row 17))).2.2
  apply priced_with_peel (c:=startSide n) (d:=actualGrid cs q l) pl ag.ends kept term.whiteTurn
    (by omega) fixed reach picks (actual_departed cs (actual q l) q l) rates
  · rw [leftOver,labor_final named]; unfold lostRoom; omega
  · unfold lostRoom; omega

#print axioms corridor_ok
end
end Chess.Cpp.Victim
