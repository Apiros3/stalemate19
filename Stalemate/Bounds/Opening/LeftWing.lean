import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Bounds.Opening.Wings
namespace Chess.Wings
open Kind

/-- Every own move must add a separate knight blocker when only four moves are available. -/
def strict (p : Pos) (c : Side) := 2 * count p c + (if p.turn=c then 1 else 0)

theorem limits {p q : Pos} {m : Move} (step : move? p m = some q) (c : Side) :
    strict q c ≤ strict p c + 1 ∧ (strict q c = strict p c + 1 →
      p.turn=c → count p c < count q c) := by
  obtain ⟨k,_,rfl⟩ := step_iff.mp step
  have rise : count (after p k m) c ≤ count p c + 1 :=
    count_damage (show guards.Nodup by decide) m.dst.1 (by
      intro x h ne
      rcases charge h with old|⟨_,eq⟩
      · exact old
      · exact False.elim (ne (congrArg Prod.fst eq.symm)))
  have side : (after p k m).turn = !p.turn := rfl
  unfold strict
  rw [side]
  by_cases same : p.turn=c
  · subst c
    simp only [ite_true,Bool.not_eq_self,↓reduceIte]
    arith
  · have other : count (after p k m) c ≤ count p c := by
      apply kept_count
      intro x _ h
      rcases charge h with old|⟨eq,dst⟩
      · exact old
      · exact False.elim (same eq)
    simp only [if_neg same]
    simp [same]; split <;> arith

theorem strict_history {p q : Pos} {ms : List Move} (game : play p ms = some q)
    (c : Side) : strict q c ≤ strict p c + ms.length := by
  induction ms generalizing p with
  | nil => simp [play] at game; subst q; simp
  | cons m ms ih =>
    rw [play] at game
    cases step : move? p m with
    | none => simp [step] at game
    | some s =>
      have tail := ih (show play s ms = some q by simpa [step] using game)
      have head := (limits step c).1
      simp only [List.length_cons]
      omega

def Slots (c : Side) (s : Sq) := s.1 ∈ guards ∧ s.2=front c

private theorem strict_filter {P Q : Nat → Bool} {l : List Nat} {y : Nat}
    (mem : y ∈ l) (one : P y = true) (zero : Q y = false)
    (sub : ∀ x, Q x = true → P x = true) : (l.filter Q).length < (l.filter P).length := by
  induction l with
  | nil => simp at mem
  | cons a l ih =>
    rcases List.mem_cons.mp mem with h|h
    · subst a
      have le : (l.filter Q).length ≤ (l.filter P).length := kept_count (fun x _ => sub x)
      simp [one,zero]; omega
    · have lt := ih h
      have head := sub a
      cases hp : P a <;> cases hq : Q a <;> simp [hp,hq] at head ⊢ <;> omega

private theorem departure {p : Pos} {m : Move} {k : Kind} (ok : allowed p k m = true)
    (rise : count p p.turn < count (after p k m) p.turn) :
    Slots p.turn m.dst ∧ ¬ Slots p.turn m.src ∧
    (after p k m).board m.src = none ∧ isCastle k m = false := by
  have dst : Slots p.turn m.dst := by
    unfold Slots
    apply Decidable.byContradiction
    intro h
    apply Nat.not_le.mpr rise
    apply kept_count
    intro x mem filled
    rcases charge filled with prev|⟨_,eq⟩
    · exact prev
    · exact (h (by rw [eq]; exact ⟨mem,rfl⟩)).elim
  have a := ok
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at a
  have src := a.1.1.1.1.2
  have ne : m.src ≠ m.dst := by
    intro eq
    have land := a.1.1.1.2
    simp [canLand,←eq,src] at land
  have noCastle : isCastle k m = false := by
    cases castle : isCastle k m with
    | false => rfl
    | true =>
      have np := of_decide_eq_true ((Bool.and_eq_true ..).mp castle).1
      have ps := a.1.2
      simp only [pseudo,if_neg (show k ≠ pawn by simp [np]),castle,if_true,castleOK,
        Bool.and_eq_true,decide_eq_true_eq] at ps
      have rank := dst.2
      rw [ps.1.1.1.1.1.2] at rank
      cases e : p.turn <;> simp [e,back,front] at rank
  have vac : (after p k m).board m.src = none := by
    simp only [after,noCastle,Bool.false_eq_true,if_false]
    split <;> simp [shift,ne]
  refine ⟨dst,?_,vac,noCastle⟩
  intro before
  have eq : (m.src.1,front p.turn) = m.src := Prod.ext rfl before.2.symm
  let P := occupied p p.turn
  let Q := fun x => P x && decide (x ≠ m.src.1)
  have one : P m.src.1 = true := fill.mpr ⟨k,eq.symm ▸ src⟩
  have zero : Q m.src.1 = false := by simp [Q]
  have less : (guards.filter Q).length < count p p.turn :=
    strict_filter before.1 one zero (fun _ h => ((Bool.and_eq_true ..).mp h).1)
  have fewer : count (after p k m) p.turn ≤ (guards.filter Q).length + 1 := by
    apply count_damage (show guards.Nodup by decide) m.dst.1
    intro x filled diff
    have old : P x = true := by
      rcases charge filled with prev|⟨_,e⟩
      · exact prev
      · exact False.elim (diff (congrArg Prod.fst e.symm))
    have nx : x ≠ m.src.1 := by
      rintro rfl
      obtain ⟨z,occ⟩ := fill.mp filled
      rw [eq,vac] at occ
      contradiction
    simp [Q,old,nx]
  omega


def base (c : Side) (s : Sq) : Prop :=
  (s.1 ≤ 2 ∧ s.2=back c) ∨ (s.1 ≤ 1 ∧ s.2=home c)
instance (c : Side) (s : Sq) : Decidable (base c s) := by unfold base; infer_instance
def fixed (p : Pos) (c : Side) := ∀ s, base c s → ∃ k, p.board s = some (c,k)
structure Rigid (p : Pos) (c : Side) : Prop where
  original : ∀ s, ¬ Slots c s → ∀ k, p.board s = some (c,k) → start.board s = some (c,k)
  free : fixed p c → occupied p c 0 ≠ true

def canReach (s t : Sq) (k : Kind) :=
  match k with
  | pawn => near s.1 t.1
  | knight => (one s.1 t.1 && two s.2 t.2) || (two s.1 t.1 && one s.2 t.2)
  | bishop => diag s t
  | rook => orth s t
  | queen => orth s t || diag s t
  | king => near s.1 t.1 && near s.2 t.2

private theorem initialSquares : ([white,black].all fun c => squares.all fun s =>
    match start.board s with
    | none => true
    | some (d,k) => decide (d=c) && canReach s (0,front c) k |>.not || decide (base c s)) = true := by
  decide +kernel

private theorem base_from_start {p : Pos} {m : Move} {k : Kind}
    (occ : start.board m.src = some (p.turn,k)) (ok : allowed p k m = true)
    (dest : m.dst = (0,front p.turn)) (castle : isCastle k m = false) : base p.turn m.src := by
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at ok
  have test := List.all_eq_true.mp (List.all_eq_true.mp initialSquares p.turn
    (by cases p.turn <;> simp [white,black])) m.src ((mem_squares _).mpr ok.1.1.1.1.1.1)
  have ps := ok.1.2
  have reach : canReach m.src m.dst k = true := by
    by_cases hp : k=pawn
    · simp only [pseudo,hp,if_true,pawnOK] at ps
      split at ps
      · rename_i same
        simp [hp,canReach,near,same]
      · simp only [Bool.and_eq_true] at ps
        simp [hp,canReach,near,ps.1.2]
    · simp only [pseudo,if_neg hp,castle,Bool.false_eq_true,if_false] at ps
      cases k <;> simp [attacks,canReach] at ps ⊢ <;> first | contradiction | exact ps.2 | exact ps.2.1
  rw [dest] at reach
  simpa [occ,reach] using test

theorem rigid_step {p q : Pos} {m : Move} {c : Side} (step : move? p m = some q)
    (rise : p.turn=c → count p c < count q c) (h : Rigid p c) : Rigid q c := by
  obtain ⟨k,ok,rfl⟩ := step_iff.mp step
  have old : ∀ s, ¬ Slots c s → ∀ z, (after p k m).board s = some (c,z) → p.board s = some (c,z) := by
    intro s ht z occ
    by_cases e : p.turn=c
    · subst c
      obtain ⟨dst,_,_,castle⟩ := departure ok (rise rfl)
      have ne : s ≠ m.dst := fun same => ht (same.symm ▸ dst)
      simp only [after,castle,Bool.false_eq_true,if_false] at occ
      split at occ
      · simp [shift,ne] at occ; exact occ.2.2
      · simp [shift,ne] at occ; exact occ.2
    · rcases new_piece occ with prev|⟨eq,_⟩|⟨eq,_⟩
      · exact prev
      · exact False.elim (e eq.symm)
      · exact False.elim (e eq.symm)
  constructor
  · exact fun s ht z occ => h.original s ht z (old s ht z occ)
  · intro full filled
    rcases charge filled with before|⟨turn,arrive⟩
    · apply h.free _ before
      intro s b
      obtain ⟨z,occ⟩ := full s b
      have no : ¬ Slots c s := by
        intro bad
        have eq := bad.2
        cases c <;> simp [base,home,back,front] at b eq <;> omega
      exact ⟨z,old s no z occ⟩
    · subst c
      obtain ⟨_,nslot,vac,castle⟩ := departure ok (rise rfl)
      have ps := ok
      simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ps
      have orig := h.original _ nslot k ps.1.1.1.1.2
      obtain ⟨z,occ⟩ := full _ (base_from_start orig ok arrive castle)
      rw [vac] at occ
      contradiction

theorem rigid_history {p q : Pos} {c : Side} {ms : List Move} (game : play p ms = some q)
    (h : Rigid p c) (eq : strict p c + ms.length ≤ strict q c) : Rigid q c := by
  induction ms generalizing p with
  | nil => simp [play] at game; subst q; exact h
  | cons m ms ih =>
    rw [play] at game
    cases step : move? p m with
    | none => simp [step] at game
    | some s =>
      have run : play s ms = some q := by simpa [step] using game
      have tail := strict_history run c
      obtain ⟨head,drop⟩ := limits step c
      simp only [List.length_cons] at eq
      exact ih run (rigid_step step (drop (by omega)) h) (by omega)

private theorem corner_adjacent {ms : List Move} {p : Pos} (game : play start ms = some p)
    (mate : stale p = true) {x : Nat} {t : Sq} (side : x=0 ∨ x=7)
    (rookHere : p.board (x,back p.turn) = some (p.turn,rook)) (ht : t ∈ squares)
    (reach : attacks p.board p.turn rook (x,back p.turn) t = true) :
    ∃ z, p.board t = some (p.turn,z) := by
  have hs : (x,back p.turn) ∈ squares := by simp [mem_squares,back]; split <;> arith
  apply friendly game hs ht rookHere reach
  cases h : canLand p t with
  | false => rfl
  | true =>
    obtain ⟨a,pin,_⟩ := officer_pin mate hs ht rookHere (by decide) (by decide) reach h
    have ka := (mem_squares _).mp (king_square game p.turn (by cases p.turn <;> decide))
    have ha := (mem_squares _).mp pin.1
    have line := pin.2.2.1
    cases v : p.turn <;> simp [v,between,mid,back] at line ka <;> arith

theorem both_of_home {ms : List Move} {p : Pos} (game : play start ms = some p)
    (mate : stale p = true)
    (rooks : ∀ x, x=0 ∨ x=7 → p.board (x,back p.turn) = some (p.turn,rook))
    (home : ∀ x, x<8 → p.board (x,back p.turn) = none ∨ p.board (x,back p.turn) = some (p.turn,baseKind x)) :
    Both p := by
  have left := rooks 0 (.inl rfl)
  have right := rooks 7 (.inr rfl)
  refine ⟨left,?_,right,?_⟩
  · have dest : (1,back p.turn) ∈ squares := by cases p.turn <;> decide
    have reach : attacks p.board p.turn rook (0,back p.turn) (1,back p.turn) = true := by
      simp [attacks,orth,clear_iff]
      intro u _ _ h
      simp only [between,mid,decide_eq_true_eq] at h
      arith
    obtain ⟨z,occ⟩ := corner_adjacent game mate (.inl rfl) left dest reach
    exact (home 1 (by decide)).resolve_left (by rw [occ]; simp)
  · have dest : (6,back p.turn) ∈ squares := by cases p.turn <;> decide
    have reach : attacks p.board p.turn rook (7,back p.turn) (6,back p.turn) = true := by
      simp [attacks,orth,clear_iff]
      intro u _ _ h
      simp only [between,mid,decide_eq_true_eq] at h
      arith
    obtain ⟨z,occ⟩ := corner_adjacent game mate (.inr rfl) right dest reach
    exact (home 6 (by decide)).resolve_left (by rw [occ]; simp)

/-- In a tight continuation no new friend can appear outside the four knight targets. -/
theorem no_arrival {p q : Pos} {c : Side} {m : Move} (step : move? p m = some q)
    (eq : strict p c + 1 = strict q c) {s : Sq} {z : Kind}
    (ht : ¬ Slots c s) (occ : q.board s = some (c,z)) :
    p.board s = some (c,z) := by
  have rise := (limits step c).2 eq.symm
  obtain ⟨k,ok,rfl⟩ := step_iff.mp step
  by_cases e : p.turn=c
  · subst c
    obtain ⟨dst,_,_,castle⟩ := departure ok (rise rfl)
    have ne : s ≠ m.dst := fun same => ht (same.symm ▸ dst)
    simp only [after,castle,Bool.false_eq_true,if_false] at occ
    split at occ
    · simp [shift,ne] at occ; exact occ.2.2
    · simp [shift,ne] at occ; exact occ.2
  · rcases new_piece occ with prev|⟨ee,_⟩|⟨ee,_⟩
    · exact prev
    · exact False.elim (e ee.symm)
    · exact False.elim (e ee.symm)

theorem no_arrival_history {p q : Pos} {c : Side} {ms : List Move}
    (game : play p ms = some q) (eq : strict p c + ms.length ≤ strict q c)
    {s : Sq} {z : Kind} (ht : ¬ Slots c s) (occ : q.board s = some (c,z)) :
    p.board s = some (c,z) := by
  induction ms generalizing p with
  | nil => simp [play] at game; subst q; exact occ
  | cons m ms ih =>
    rw [play] at game
    cases step : move? p m with
    | none => simp [step] at game
    | some r =>
      have run : play r ms = some q := by simpa [step] using game
      have tail := strict_history run c
      have head := (limits step c).1
      simp only [List.length_cons] at eq
      exact no_arrival step (c:=c) (by omega) ht (ih run (by omega))

private theorem queen_stays {p q : Pos} {m : Move} {c : Side} (step : move? p m = some q)
    (eq : strict p c + 1 = strict q c)
    (noEnemy : ∀ x k, q.board (x,back c) ≠ some (!c,k))
    (srcQ : p.board (3,back c) = some (c,queen))
    (e2 : ∃ z, p.board (4,home c) = some (c,z)) :
    q.board (3,back c) = some (c,queen) := by
  have rise := (limits step c).2 eq.symm
  obtain ⟨k,ok,rfl⟩ := step_iff.mp step
  have facts := ok
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at facts
  have src := facts.1.1.1.1.2
  have ps := facts.1.2
  let d1 : Sq := (3,back c)
  have away : d1 ≠ m.src := by
    intro de
    rw [← de] at src
    have pair := Prod.mk.inj (Option.some.inj (srcQ.symm.trans src))
    have d := (departure ok (by simpa [pair.1] using rise pair.1.symm)).1
    obtain ⟨z,occ⟩ := e2
    have eq3 : m.src=(3,back p.turn) := by rw [←de,←pair.1]
    rw [←pair.2] at ps
    simp [pseudo,isCastle,attacks] at ps
    have geom := ps.2.1
    have targets : m.dst.1=0 ∨ m.dst.1=2 ∨ m.dst.1=5 ∨ m.dst.1=7 := by
      simpa [guards] using d.1
    have betweenQ : between m.src m.dst (4,home c) = true := by
      rw [eq3] at geom ⊢
      rw [pair.1]
      have dr := d.2
      cases v : p.turn <;> simp [v,back,front,home,between,orth,diag,mid] at geom dr ⊢ <;> arith
    have sq : (4,home c) ∈ squares := by cases c <;> decide
    have free := (clear_iff ..).mp ps.2.2 _ sq betweenQ
    rw [occ] at free
    contradiction
  have coord : isCastle k m = true → d1 ≠ transit p.turn (short m) ∧ d1 ≠ corner p.turn (short m) := by
    intro castle
    have ne : p.turn ≠ c := by
      intro e
      subst c
      rw [(departure ok (rise rfl)).2.2.2] at castle
      contradiction
    have b : back c ≠ back p.turn := by
      have diff : ∀ a b : Side, a ≠ b → back b ≠ back a := by decide
      exact diff _ _ ne
    simp [corner,transit,d1,b]
  have ep : takeEP p k m = true → d1 ≠ (m.dst.1,m.src.2) := by
    intro h
    have rank := (of_decide_eq_true h).2.2.2.2
    cases c <;> cases v : p.turn <;> simp [v] at rank <;> simp [d1,back,rank]
  let kind := if promotes p.turn k m.dst then m.promote else k
  have atD : (after p k m).board d1 = shift p.board m.src m.dst (p.turn,kind) d1 := by
    simp only [after]
    split
    · rename_i h
      simp [shift,(coord h).1,(coord h).2,kind]
    · split
      · rename_i h
        simp [ep h,kind]
      · rfl
  have dest : d1 ≠ m.dst := by
    intro de
    have same : p.turn=c := by
      by_cases g : p.turn=c
      · exact g
      · have h : p.turn = !c := (show ∀ a b : Side, a ≠ b → a = !b by decide) _ _ g
        exact False.elim (noEnemy 3 kind (by change (after p k m).board d1 = _; rw [atD]; simp [shift,de,h]))
    have land := facts.1.1.1.2
    simp [canLand,←de,d1,srcQ,same] at land
  change (after p k m).board d1 = _
  rw [atD]
  simpa [shift,dest,away] using (show p.board d1 = some (c,queen) from srcQ)

theorem queen_history {p q : Pos} {c : Side} {ms : List Move}
    (game : play p ms = some q) (eq : strict p c + ms.length ≤ strict q c)
    (noEnemy : ∀ l ms' r, ms = l ++ ms' → play p l = some r → ∀ x k, r.board (x,back c) ≠ some (!c,k))
    (srcQ : p.board (3,back c) = some (c,queen))
    (e2 : ∃ z, q.board (4,home c) = some (c,z)) :
    q.board (3,back c) = some (c,queen) := by
  induction ms generalizing p with
  | nil => simp [play] at game; subst q; exact srcQ
  | cons m ms ih =>
    have e : ∃ z, p.board (4,home c) = some (c,z) := by
      obtain ⟨z,occ⟩ := e2
      exact ⟨z,no_arrival_history game eq (by cases c <;> simp [Slots,home,front]) occ⟩
    rw [play] at game
    cases step : move? p m with
    | none => simp [step] at game
    | some r =>
      have run : play r ms = some q := by simpa [step] using game
      have tail := strict_history run c
      have head := (limits step c).1
      simp only [List.length_cons] at eq
      apply ih run (by omega)
      · intro l ms' t es hg
        exact noEnemy (m::l) ms' t (by simp [es]) (by simp [play,step,hg])
      · exact queen_stays step (by omega) (noEnemy [m] ms r rfl (by simp [play,step])) srcQ e

private theorem e2_friend {ms : List Move} {p : Pos} (game : play start ms = some p)
    (mate : stale p = true) (both : Both p) (king : p.royal p.turn = (4,back p.turn)) :
    ∃ z, p.board (4,home p.turn) = some (p.turn,z) := by
  have mem : (6,back p.turn) ∈ squares := by cases p.turn <;> decide
  have dest : (4,home p.turn) ∈ squares := by cases p.turn <;> decide
  have move : attacks p.board p.turn Kind.knight (6,back p.turn) (4,home p.turn) = true := by
    cases p.turn <;> rfl
  rcases knight_pinned_or_blocked mate mem both.rightKnight with ⟨a,pin⟩|block
  · have ha := (mem_squares _).mp pin.1
    have line := pin.2.2.1
    rw [king] at line
    have eq : a = (7,back p.turn) := by
      rcases a with ⟨x,y⟩
      cases v : p.turn <;> simp [v,between,mid,back] at line ha ⊢ <;> arith
    obtain ⟨d,z,occ,ne,_⟩ := pin.2.1
    rw [eq,both.rightRook] at occ
    exact False.elim (ne (Prod.mk.inj (Option.some.inj occ)).1.symm)
  · exact friendly game mem dest both.rightKnight move (block _ dest move)

private theorem fixed_left {ms : List Move} {p : Pos} (game : play start ms = some p)
    (mate : stale p = true) (both : Both p) (station : p.royal p.turn = (4,back p.turn))
    (q : p.board (3,back p.turn) = some (p.turn,queen))
    (backOnly : ∀ x, x<8 → p.board (x,back p.turn) = none ∨ p.board (x,back p.turn) = some (p.turn,baseKind x)) :
    fixed p p.turn := by
  have h1 : (3,back p.turn) ∈ squares := by cases p.turn <;> decide
  have h2 : (2,back p.turn) ∈ squares := by cases p.turn <;> decide
  have h3 : (1,home p.turn) ∈ squares := by cases p.turn <;> decide
  have h4 : (0,home p.turn) ∈ squares := by cases p.turn <;> decide
  have reachQ : attacks p.board p.turn queen (3,back p.turn) (2,back p.turn) = true := by
    simp [attacks,orth,clear_iff]
    intro u _ _ h
    simp only [between,mid,decide_eq_true_eq] at h
    arith
  obtain ⟨_,onC⟩ := friendly game h1 h2 q reachQ (queen_blocked mate h1 h2 q reachQ)
  have bishopHere : p.board (2,back p.turn) = some (p.turn,bishop) :=
     (backOnly 2 (by decide)).resolve_left (by rw [onC]; simp)
  have reachB : attacks p.board p.turn bishop (2,back p.turn) (1,home p.turn) = true := by
    cases v : p.turn <;> simp [attacks,diag,back,home,clear_iff]
    all_goals
      intro x y _ h
      simp only [between,mid,decide_eq_true_eq] at h
      arith
  have no : canLand p (1,home p.turn) = false := by
    cases land : canLand p (1,home p.turn) with
    | false => rfl
    | true =>
      obtain ⟨a,pin,_⟩ := officer_pin mate h2 h3 bishopHere (by decide) (by decide) reachB land
      have line := pin.2.2.1
      have midQ : between a (p.royal p.turn) (3,back p.turn) = true := by
        rw [station] at line ⊢
        simp only [between,decide_eq_true_eq,mid] at line ⊢
        right; left; arith
      have none := pin.2.2.2 _ h1 midQ (by simp)
      rw [q] at none
      contradiction
  have onB := friendly game h2 h3 bishopHere reachB no
  have reachR : attacks p.board p.turn rook (0,back p.turn) (0,home p.turn) = true := by
    cases v : p.turn <;> simp [attacks,orth,home,back,clear_iff]
    all_goals
      intro x y _ h
      simp only [between,mid,decide_eq_true_eq] at h
      arith
  have onA := corner_adjacent game mate (.inl rfl) both.leftRook h4 reachR
  rintro ⟨x,y⟩ anchor
  simp only [base] at anchor
  rcases anchor with ⟨lt,rfl⟩|⟨lt,rfl⟩
  · have hx : x=0 ∨ x=1 ∨ x=2 := by arith
    rcases hx with rfl|rfl|rfl
    · exact ⟨_,both.leftRook⟩
    · exact ⟨_,both.leftKnight⟩
    · exact ⟨_,bishopHere⟩
  · have hx : x=0 ∨ x=1 := by arith
    rcases hx with rfl|rfl
    · exact onA
    · exact onB

theorem wings_ten {ms : List Move} {p : Pos} (game : play start ms = some p)
    (mate : stale p = true)
    (rooks : ∀ x, x=0 ∨ x=7 → p.board (x,back p.turn) = some (p.turn,rook))
    (home : ∀ x, x<8 → p.board (x,back p.turn) = none ∨ p.board (x,back p.turn) = some (p.turn,baseKind x))
    (noEnemy : ∀ l ms' q, ms = l ++ ms' → play start l = some q → ∀ x k, q.board (x,back p.turn) ≠ some (!p.turn,k)) :
    10 ≤ ms.length := by
  have both := both_of_home game mate rooks home
  by_cases station : p.royal p.turn = (4,back p.turn)
  · by_cases enough : 10 ≤ ms.length
    · exact enough
    have eq : strict start p.turn + ms.length ≤ strict p p.turn := by
      have last : strict p p.turn = 9 := by simp [strict,four_filled game mate both]
      have init : strict start p.turn ≤ 1 := by cases p.turn <;> decide +kernel
      have lim : ms.length = 8 ∨ ms.length = 9 := by have := (wings_bound game mate both).1; omega
      rcases lim with l|l
      · omega
      · have turn := final_turn game
        rw [l] at turn
        have blk : p.turn = black := turn
        have zero : strict start p.turn = 0 := by rw [blk]; decide +kernel
        omega
    have e2 := e2_friend game mate both station
    have queenHere := queen_history game eq noEnemy (by cases p.turn <;> rfl) e2
    have fixed := fixed_left game mate both station queenHere home
    have r : Rigid start p.turn := by
      constructor
      · exact fun _ _ _ h => h
      · intro _
        cases p.turn <;> decide
    have rigid := rigid_history game r eq
    exact False.elim (rigid.free fixed (knight_occupant (u:=0) game mate (by decide) both.leftRook both.leftKnight))
  · exact (wings_bound game mate both).2 station

#print axioms wings_ten
end Chess.Wings
