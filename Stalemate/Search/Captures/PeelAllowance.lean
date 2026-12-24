import Stalemate.Search.Captures.PeelProgress
namespace Chess.Cpp.Deaths
open Kind Ledger Groups

variable {d : Table} {p q : Pos} {l out : Labels} {ms : List Move}
  {pending : Option Bool} {r : Residual} {c : Side} {tg : Targets}
  {extra : Sq → Bool} {a s : Sq} {left : Nat} {z : Kind}

private theorem sum_replace {f g : Sq → Nat} {xs : List Sq}
    (nd : xs.Nodup) (mem : a ∈ xs) (eq : ∀ b∈xs, b≠a → f b=g b) :
    (xs.map f).sum + g a = (xs.map g).sum + f a := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨n,rest⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with same|later
    · subst x
      have maps : xs.map f=xs.map g := by
        apply List.map_congr_left
        intro b hb
        apply eq b (List.mem_cons_of_mem _ hb)
        rintro rfl
        contradiction
      rw [maps]
      omega
    · have same := eq x (by simp) (by rintro rfl; contradiction)
      have restEq := ih rest later (fun b hb => eq b (List.mem_cons_of_mem _ hb))
      omega

def leftOver (d : Table) (extra : Sq → Bool) (tg : Targets) (q : Pos) (out : Labels) :=
  (labor tg q out - survivorBill d extra tg).toNat

def allowance (d : Table) (extra : Sq → Bool) (tg : Targets) (left : Nat) (a : Sq) :=
  namedCost d extra tg a - refCost d.mode a + left

theorem spare_bound (h : Plans d.mode {start with turn:=c} birth ms q out)
    (ends : EndsAt tg q out) (turn : q.turn=white) (limit : ms.length/2 ≤ 9)
    (geom : Geometry d) (chosen : Selected d q out)
    (returning : Departed extra d.mode q out) :
    survivorBill d extra tg + leftOver d extra tg q out +
      sumConsumes tg {start with turn:=c} birth ms ≤ ms.length/2 := by
  have b := h.labor_budget (initial_valid 5) turn tg
  rw [labor_zero] at b
  have a := survivor_paid h ends turn limit geom chosen returning
  unfold leftOver
  omega

/-- Replace one lower bound by the full actual payment on that identity.
    All other lower bounds remain independently chargeable. This justifies
    letting each individual predecessor test spend the whole spare amount. -/
theorem allowance_sound (h : Plans d.mode {start with turn:=c} birth ms q out)
    (ends : EndsAt tg q out) (turn : q.turn=white) (limit : ms.length/2 ≤ 9)
    (geom : Geometry d) (chosen : Selected d q out)
    (returning : Departed extra d.mode q out) (hs : s ∈ squares)
    (occ : q.board s=some (white,z)) (named : tg (out s).origin≠none)
    (leftBudget : leftOver d extra tg q out ≤ left) :
    (out s).paid ≤ refCost d.mode (out s).origin +
      allowance d extra tg left (out s).origin := by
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
  let actual := fun a => if a=(out s).origin then (out s).paid else namedCost d extra tg a
  have lifted : ((origins.map actual).sum:Int) ≤ labor tg q out := by
    apply funding (l:=out) origins_once
    · intro u
      unfold unit survivorRate
      split <;> try omega
    · intro a ha
      by_cases eq : a=(out s).origin
      · subst a
        refine .inr ⟨s,hs,rfl,?_⟩
        cases name : tg (out s).origin with
        | none => contradiction
        | some _ => simp [unit,survivorRate,actual,occ,white,name]
      · simp only [actual,if_neg eq]
        cases req : tg a with
        | none => exact .inl (by simp [namedCost,req])
        | some goal =>
          obtain ⟨t,y⟩ := goal
          obtain ⟨ht,atT,id⟩ := findWhite_info (ends _ ha _ req)
          have lower := local_charge valid sh track force returning cap ht atT
          rw [id] at lower
          exact .inr ⟨t,ht,id,by simp [namedCost,unit,atT,survivorRate,id,req,white,lower]⟩
  have eq := sum_replace (f:=actual) (g:=namedCost d extra tg)
    origins_once (in_origins valid occ) (fun _ _ ne => if_neg ne)
  rw [show actual (out s).origin=(out s).paid by simp [actual]] at eq
  simp only [leftOver,survivorBill] at leftBudget
  unfold allowance
  omega

/-- The chosen set of extra home departures consists exactly of the
    officers that returned home without being forced by a castling lane. -/
def actualExtra (mode : Option Bool) (tg : Targets) (out : Labels) (a : Sq) : Bool :=
  decide (a.2=0) && !lane mode a &&
    (tg a).any fun t => decide (t.square=refSquare mode a ∧
      refCost mode a < (out (refSquare mode a)).paid)

theorem actual_departed (mode : Option Bool) (tg : Targets) (q : Pos) (out : Labels) :
    Departed (actualExtra mode tg out) mode q out := by
  intro a chosen held
  obtain ⟨_,_,_,zero⟩ := held
  cases req : tg a <;> simp [actualExtra,req,zero] at chosen

structure CaseMask (d : Table) (tg : Targets) (r : Residual) (q : Pos) (out : Labels) : Prop where
  unpromoted : ∀ s z, Held r q s z → (out s).origin.2=1 → z=pawn
  named : ∀ s z, Held r q s z → tg (out s).origin≠none
  castleOn : r.castle=true → d.mode≠none
  pair : ∀ s z, Held r q s z → involved d.mode (out s).origin=true → r.castle=true

theorem legal_allowance (h : Plans d.mode {start with turn:=c} birth ms q out)
    (ends : EndsAt tg q out) (turn : q.turn=white) (limit : ms.length/2 ≤ 9)
    (geom : Geometry d) (chosen : Selected d q out)
    (kin : CaseMask d tg r q out)
    (price : r.allowance=allowance d (actualExtra d.mode tg out) tg left)
    (paid : leftOver d (actualExtra d.mode tg out) tg q out ≤ left) :
    LegalMask d r q out := by
  refine ⟨kin.unpromoted,kin.castleOn,kin.pair,?_⟩
  intro s z held
  rw [price]
  exact allowance_sound h ends turn limit geom chosen (actual_departed _ _ _ _)
    held.1 held.2.2 (kin.named _ _ held) paid

theorem priced_with_peel (h : Plans d.mode {start with turn:=c} birth ms q out)
    (ends : EndsAt tg q out) (kept : tg (4,0)≠none)
    (turn : q.turn=white) (limit : ms.length/2 ≤ 9)
    (walls : Walls f {start with turn:=c} ms)
    (geom : Geometry d) (chosen : Selected d q out)
    (returning : Departed extra d.mode q out) (rates : Writes f tg d room)
    (available : ms.length/2 ≤ survivorBill d extra tg + leftOver d extra tg q out + room) (small : room ≤ 9) :
    Corridor f {start with turn:=c} birth ms := by
  have bound := spare_bound h ends turn limit geom chosen returning
  exact corridor h ends kept walls (initial_screens h chosen) geom rates (by omega) small

#print axioms priced_with_peel
#print axioms legal_allowance
#print axioms spare_bound
end Chess.Cpp.Deaths
