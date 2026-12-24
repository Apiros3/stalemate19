import Stalemate.Constructive.Lists
import Stalemate.Search.Captures.DeathPayments
namespace Chess.Cpp.Deaths
open Ledger Kind Groups

variable {d : Table} {p q : Pos} {l out : Labels} {ms : List Move}
  {extra : Sq → Bool} {tg : Targets} {f : Surface} {room : Nat} {c : Side}

def namedCost (d : Table) (extra : Sq → Bool) (tg : Targets) (a : Sq) : Nat :=
  match tg a with
  | none => 0
  | some t => chargeOnce d extra a t.square t.kind

def survivorBill (d : Table) (extra : Sq → Bool) (tg : Targets) :=
  (origins.map (namedCost d extra tg)).sum

private theorem perm_sum {xs ys : List Int} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem funding {xs ys : List Sq} {u : Sq → Nat} {v : Sq → Int}
    (nd : xs.Nodup) (pos : ∀ s, 0 ≤ v s)
    (each : ∀ a ∈ xs, u a=0 ∨ ∃ s ∈ ys, (l s).origin=a ∧ (u a:Int) ≤ v s) :
    ((xs.map u).sum:Int) ≤ (ys.map v).sum := by
  induction xs generalizing ys with
  | nil =>
    clear nd each
    induction ys with
    | nil => simp
    | cons b ys ih =>
      have nn := pos b
      simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at ih ⊢
      omega
  | cons a xs ih =>
    obtain ⟨ne,rest⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons,Int.natCast_add]
    rcases each a (by simp) with zero|⟨s,mem,id,lo⟩
    · rw [zero]
      simpa using ih rest (ys:=ys) (fun b hb => each b (List.mem_cons_of_mem _ hb))
    · letI : BEq Sq := instBEqOfDecidableEq
      have later := ih rest (ys:=ys.erase s) (by
        intro b hb
        rcases each b (List.mem_cons_of_mem _ hb) with free|⟨t,there,label,cost⟩
        · exact .inl free
        have diff : t≠s := by
          intro eq
          rw [eq,id] at label
          exact ne (label.symm ▸ hb)
        exact .inr ⟨t,(List.finite_mem_erase_of_ne diff).mpr there,label,cost⟩)
      rw [perm_sum ((List.finite_perm_cons_erase mem).map v),List.map_cons,List.sum_cons]
      omega

theorem survivor_paid (h : Plans d.mode {start with turn:=c} birth ms q out)
    (ends : EndsAt tg q out) (turn : q.turn=white) (limit : ms.length/2 ≤ 9)
    (geom : Geometry d) (chosen : Selected d q out)
    (returning : Departed extra d.mode q out) :
    (survivorBill d extra tg : Int) ≤ labor tg q out := by
  have g : Valid 5 ({start with turn:=c} : Pos).board birth := initial_valid 5
  have share : Shared (played d d.mode) {start with turn:=c} birth := by
    have zero : played d d.mode=none := by unfold played; cases d.mode <;> rfl
    rw [zero];exact shared_start
  obtain ⟨valid,sh,track,force⟩ := end_track h g pristine_start (.inr rfl)
    share (start_tracks geom g rfl) geom chosen
  have upper := (history h.trace g turn).2.2 .labor
  have emp : mass 5 .labor ({start with turn:=c} : Pos).board birth=0 :=
    initial_mass 5 (by decide) .labor
  rw [emp,budget] at upper
  have cap : mass 5 .labor q.board out ≤ 9 := by omega
  apply funding (l:=out) origins_once
  · intro s
    unfold unit survivorRate
    split <;> try omega
  · intro a ha
    cases req : tg a with
    | none => exact .inl (by simp [namedCost,req])
    | some goal =>
      obtain ⟨s,z⟩ := goal
      obtain ⟨hs,occ,id⟩ := findWhite_info (ends _ ha _ req)
      have lower := local_charge valid sh track force returning cap hs occ
      rw [id] at lower
      exact .inr ⟨s,hs,id,by simp [namedCost,unit,occ,survivorRate,id,req,white,lower]⟩

theorem survivor_room (h : Plans d.mode {start with turn:=c} birth ms q out)
    (ends : EndsAt tg q out) (turn : q.turn=white) (limit : ms.length/2 ≤ 9)
    (geom : Geometry d) (chosen : Selected d q out)
    (returning : Departed extra d.mode q out) :
    survivorBill d extra tg + sumConsumes tg {start with turn:=c} birth ms ≤ ms.length/2 := by
  have b := h.labor_budget (initial_valid 5) turn tg
  rw [labor_zero] at b
  have a := survivor_paid h ends turn limit geom chosen returning
  omega

/-- For any accepted stationary-home case whose one-time charge fits the
    actual survivor bill, the remaining budget covers every death edge. -/
theorem priced_corridor (h : Plans d.mode {start with turn:=c} birth ms q out)
    (ends : EndsAt tg q out) (kept : tg (4,0)≠none)
    (turn : q.turn=white) (limit : ms.length/2 ≤ 9)
    (walls : Walls f {start with turn:=c} ms)
    (geom : Geometry d) (chosen : Selected d q out)
    (returning : Departed extra d.mode q out) (rates : Writes f tg d room)
    (available : ms.length/2 ≤ survivorBill d extra tg + room) (small : room ≤ 9) :
    Corridor f {start with turn:=c} birth ms := by
  have bound := survivor_room h ends turn limit geom chosen returning
  exact corridor h ends kept walls (initial_screens h chosen) geom rates (by omega) small

#print axioms survivor_room
#print axioms priced_corridor
end Chess.Cpp.Deaths
