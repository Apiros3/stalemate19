import Stalemate.Search.Captures.PeelUsed

/-! The two-move guard before trySet. The forced home officers and the
    chosen extra departures are counted together, once per initial identity. -/
namespace Chess.Cpp.Deaths
open Kind Ledger Groups Reconstruct

variable {d : Table} {q : Pos} {out : Labels} {ms : List Move}
  {c : Side} {tg : Targets} {a : Sq} {mode : Option Bool}

def forcedHome (mode : Option Bool) (tg : Targets) (a : Sq) : Bool :=
  decide (a.2=0) && lane mode a &&
    (tg a).any fun t => decide (t.square=refSquare mode a)

def returnMask (mode : Option Bool) (tg : Targets) (out : Labels) (a : Sq) :=
  actualExtra mode tg out a || forcedHome mode tg a

def returnCount (mode : Option Bool) (tg : Targets) (out : Labels) :=
  (origins.filter (returnMask mode tg out)).length

theorem return_data (ha : a ∈ origins) (hit : returnMask mode tg out a=true) :
    a.2=0 ∧ (lane mode a || actualExtra mode tg out a)=true ∧
    ∃ t, tg a=some t ∧ t.square=refSquare mode a := by
  rcases (Bool.or_eq_true ..).mp hit with more|force
  · obtain ⟨row,_,goal⟩ := picked_extra mode tg out _ ha more
    exact ⟨row,by simp [more],goal⟩
  · cases eq : tg a with
    | none => simp [forcedHome,eq] at force
    | some t =>
      simp [forcedHome,eq] at force
      exact ⟨force.1.1,by simp [force.1.2],t,rfl,force.2⟩

def returnPay (mode : Option Bool) (tg : Targets) (q : Pos) (out : Labels) (a : Sq) :=
  (if 0 ≤ Keys.get (signature q out) a then Keys.fare (signature q out) mode a else 0) +
    (if returnMask mode tg out a then 2 else 0)

private theorem sum_return (mode : Option Bool) (tg : Targets) (q : Pos) (out : Labels) :
    (origins.map (returnPay mode tg q out)).sum =
      Keys.spend (signature q out) mode + 2*returnCount mode tg out := by
  unfold Keys.spend Keys.active returnCount
  induction origins with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq]
    by_cases active : 0 ≤ Keys.get (signature q out) a <;>
      cases paid : returnMask mode tg out a <;>
      simp only [returnPay,active,paid,if_true,if_false,Bool.false_eq_true,
        List.map_cons,List.sum_cons,List.length_cons] <;> omega

theorem spend_returns (valid : Valid 5 q.board out) (ends : EndsAt tg q out)
    (sh : Shared d.mode q out) (track : Tracks d none q out)
    (force : ∀ a, lane d.mode a=true → ¬Frozen d.mode q out a)
    (cap : mass 5 .labor q.board out ≤ 9) :
    ((Keys.spend (signature q out) d.mode + 2*returnCount d.mode tg out : Nat) : Int)
      ≤ mass 5 .labor q.board out := by
  rw [←sum_return]
  apply funding (l:=out) origins_once
  · intro s
    cases q.board s with
    | none => exact Int.le_refl _
    | some u => obtain ⟨b,k⟩ := u; cases b <;> simp [value]
  · intro a ha
    by_cases hit : returnMask d.mode tg out a=true
    · obtain ⟨row,both,t,req,home⟩ := return_data ha hit
      have info := findWhite_info (ends _ ha _ req)
      obtain ⟨hs,occ,id⟩ := info
      have lower := local_charge valid sh track force (actual_departed d.mode tg q out) cap hs occ
      have fare := Keys.fare_at (cs:=d.mode) valid hs occ
      rw [id,chargeOnce,if_neg (by omega),if_pos home.symm,if_pos both] at lower
      rw [id,trip,if_pos row,←home,officerDistance_admissible.1 t.kind _ hs,Nat.add_zero] at fare
      have live := (Keys.endpoint_origin valid hs occ).1
      rw [id] at live
      have nonneg := (Keys.active_iff.mp live).2
      refine .inr ⟨t.square,hs,id,?_⟩
      simp [returnPay,nonneg,hit,fare,occ,value,white]
      omega
    · by_cases live : 0 ≤ Keys.get (signature q out) a
      · have mem := Keys.active_iff.mpr ⟨ha,live⟩
        obtain ⟨hs,id,z,occ⟩ := Keys.located mem
        have lower := Keys.fare_bound valid sh mem
        refine .inr ⟨_,hs,id,?_⟩
        simp [returnPay,live,hit,occ,value,white,lower]
      · exact .inl (by simp [returnPay,live,hit])

theorem returnCount_eq (mode : Option Bool) (tg : Targets) (out : Labels) :
    returnCount mode tg out = (origins.filter (actualExtra mode tg out)).length +
      (origins.filter (forcedHome mode tg)).length := by
  unfold returnCount
  induction origins with
  | nil => rfl
  | cons a xs ih =>
    have unique : actualExtra mode tg out a=true → forcedHome mode tg a=false := by
      intro yes
      have laneOff : lane mode a=false :=
        by simpa using ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp yes).1).2
      simp [forcedHome,laneOff]
    cases ex : actualExtra mode tg out a <;> cases fh : forcedHome mode tg a <;>
      simp only [List.filter_cons,returnMask,ex,fh,Bool.false_or,Bool.true_or,Bool.false_eq_true,
        if_false,if_true,List.length_cons] <;> first | omega | simp_all

def AcceptedReal (d : Table) (tg : Targets) (q : Pos) (out : Labels) (budget : Nat) :=
  let extra := actualExtra d.mode tg out
  ∃ left, ExtraCase d.mode tg extra ∧
    HomeRule d tg extra ∧
    survivorBill d extra tg + left = Keys.spend (signature q out) d.mode + budget ∧
    (∀ s z, Held (initialMask d tg extra q out left) q s z →
      (Active d out s ↔ Moving d extra (out s).origin s)) ∧
    trySet d q out (scanOrder tg) 65 (initialMask d tg extra q out left)=true

theorem real_accepted {budget : Nat} (ok : AcceptedReal d tg q out budget) :
    Accepted d tg q out budget := by
  exact ⟨actualExtra d.mode tg out,ok⟩

theorem accepted_returns (h : Plans d.mode {start with turn:=c} birth ms q out)
    (ends : EndsAt tg q out) (named : AllNamed tg q out)
    (turn : q.turn=white) (limit : ms.length/2 ≤ 9)
    (geom : Geometry d) (rule : HomeRule d tg (actualExtra d.mode tg out)) :
    ∃ budget, 2*returnCount d.mode tg out ≤ budget ∧ AcceptedReal d tg q out budget ∧
      (Keys.spend (signature q out) d.mode : Int) + budget ≤ mass 5 .labor q.board out := by
  let ex := actualExtra d.mode tg out
  let left := leftOver d ex tg q out
  have chosen := chosen_home h ends geom rule
  have g : Valid 5 ({start with turn:=c} : Pos).board birth := initial_valid 5
  have share : Shared (played d d.mode) {start with turn:=c} birth := by
    have zero : played d d.mode=none := by unfold played; cases d.mode <;> rfl
    rw [zero];exact shared_start
  obtain ⟨valid,sh,track,force⟩ := end_track h g pristine_start (.inr rfl)
    share (start_tracks geom g rfl) geom chosen
  have base := Keys.spend_le valid sh
  have lo := survivor_paid h ends turn limit geom chosen (actual_departed d.mode tg q out)
  rw [labor_final named] at lo
  let budget := (mass 5 .labor q.board out - Keys.spend (signature q out) d.mode).toNat
  refine ⟨budget,?_,⟨left,picked_extra _ _ _,rule,?_,?_,?_⟩,?_⟩
  · have upper := (history h.trace g turn).2.2 .labor
    have emp : mass 5 .labor ({start with turn:=c} : Pos).board birth=0 :=
      initial_mass 5 (by decide) .labor
    rw [emp,Ledger.budget] at upper
    have cost := spend_returns valid ends sh track force (by omega)
    unfold budget
    omega
  · unfold left ex
    rw [leftOver,labor_final named]
    unfold budget
    omega
  · exact (no_failure h ends turn limit geom chosen (Nat.le_refl left)
      (initialMask d tg ex q out left) (starting_case named) rfl).1
  · apply trySet_success (no_failure h ends turn limit geom chosen (Nat.le_refl left))
      (starting_case named) rfl
    · exact fun _ _ held => order_complete valid ends (starting_case named) held
    · exact Nat.lt_succ_of_le (show size _ ≤ squares.length from List.length_filter_le _ _)
  · unfold budget
    omega

#print axioms accepted_returns
end Chess.Cpp.Deaths
