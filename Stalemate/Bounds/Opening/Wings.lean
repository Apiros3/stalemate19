import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Chess.Minimum
import Stalemate.Bounds.Opening.Officers

namespace Chess.Wings
open Kind

/-- A player who moved last did not leave a king in check.
    Record all royal occupants, so an enemy king cannot serve as a knight blocker. -/
def Known (p : Pos) := ∀ s ∈ squares, ∀ c, p.board s = some (c,king) → s = p.royal c

theorem known_start : Known start := by
  intro s hs c
  obtain ⟨x,y⟩ := s
  have inside := (mem_squares _).mp hs
  simp only at inside
  have rank : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 := by omega
  rcases rank with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [start,show ¬ x ≥ 8 by omega,baseKind,back]
  all_goals intro eq h; subst c; simp only [Bool.false_eq_true,if_false,if_true,and_true]; repeat first | split at h | contradiction | omega

private theorem remains {p : Pos} {k : Kind} {m : Move} {s : Sq} {c : Side}
    (occ : (after p k m).board s = some (c,king)) :
    (p.board s = some (c,king) ∧ s ≠ m.src) ∨
    (c = p.turn ∧ s = m.dst ∧ (if promotes p.turn k m.dst then m.promote else k) = king) := by
  let b := shift p.board m.src m.dst (p.turn,if promotes p.turn k m.dst then m.promote else k)
  have base : b s = some (c,king) := by
    simp only [after] at occ
    split at occ
    · change shift b _ _ _ s = _ at occ
      unfold shift at occ
      split at occ
      · simp at occ
      · split at occ
        · contradiction
        · exact occ
    · split at occ
      · change (if s=(m.dst.1,m.src.2) then none else b s) = _ at occ
        split at occ
        · contradiction
        · exact occ
      · exact occ
  unfold b shift at base
  split at base
  · rename_i dst
    simp only [Option.some.injEq,Prod.mk.injEq] at base
    exact .inr ⟨base.1.symm,dst,base.2⟩
  · split at base
    · contradiction
    · exact .inl ⟨base,by assumption⟩

theorem known_step {p q : Pos} {m : Move} (h : Known p) (step : move? p m = some q) :
    Known q ∧ attacked q.board (!q.turn) (q.royal (!q.turn)) = false := by
  obtain ⟨k,ok,rfl⟩ := step_iff.mp step
  simp only [allowed,inside,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  constructor
  · intro s mem c occ
    rcases remains occ with ⟨before,ne⟩|⟨e,g,zz⟩
    · have eq := h s mem c before
      change s = (if c=p.turn ∧ k=king then m.dst else p.royal c)
      split
      · rename_i both
        rcases both with ⟨rfl,rfl⟩
        have src := h _ ((mem_squares _).mpr ok.1.1.1.1.1.1) _ ok.1.1.1.1.2
        exact False.elim (ne (eq.trans src.symm))
      · exact eq
    · have pr := ok.1.1.2
      split at zz
      · rename_i yes
        simp [yes,zz] at pr
      · simp [after,e,g,zz]
  · simpa [after] using ok.2

theorem known_game {ms : List Move} {p q : Pos} (h : Known p)
    (last : attacked p.board (!p.turn) (p.royal (!p.turn)) = false)
    (game : play p ms = some q) :
    Known q ∧ attacked q.board (!q.turn) (q.royal (!q.turn)) = false := by
  induction ms generalizing p with
  | nil => simp [play] at game; subst q; exact ⟨h,last⟩
  | cons m ms ih =>
    rw [play] at game
    cases step : move? p m with
    | none => simp [step] at game
    | some s =>
      obtain ⟨ks,ls⟩ := known_step h step
      exact ih ks ls (by simpa [step] using game)

theorem friendly {ms : List Move} {q : Pos} (game : play start ms = some q)
    {s t : Sq} {k : Kind} (hs : s ∈ squares) (ht : t ∈ squares)
    (piece : q.board s = some (q.turn,k)) (reach : attacks q.board q.turn k s t = true)
    (land : canLand q t = false) : ∃ z, q.board t = some (q.turn,z) := by
  obtain ⟨known,last⟩ := known_game known_start (by decide +kernel) game
  unfold canLand at land
  split at land
  · contradiction
  · rename_i d z occ
    by_cases eq : d=q.turn
    · exact ⟨z,eq ▸ occ⟩
    have enemy : d = !q.turn := (show ∀ a b : Side, a ≠ b → a = !b by decide) _ _ eq
    have zk : z=king := by simpa [eq] using land
    subst z
    have royal := known _ ht _ occ
    rw [enemy] at royal
    have hit : attacked q.board (!q.turn) (q.royal (!q.turn)) = true :=
      (attack_iff ..).mpr ⟨s,hs,q.turn,k,piece,by simp,royal ▸ reach⟩
    rw [hit] at last
    contradiction

def guards := [0,2,5,7]
def occupied (p : Pos) (c : Side) (x : Nat) : Bool :=
  match p.board (x,front c) with
  | some (d,_) => decide (d=c)
  | none => false
def count (p : Pos) (c : Side) := (guards.filter (occupied p c)).length

theorem fill {p : Pos} {c : Side} {x : Nat} :
    occupied p c x = true ↔ ∃ z, p.board (x,front c) = some (c,z) := by
  unfold occupied
  cases p.board (x,front c) with
  | none => simp
  | some a => rcases a with ⟨d,z⟩; simp

theorem charge {p : Pos} {k : Kind} {m : Move} {c : Side} {x : Nat}
    (filled : occupied (after p k m) c x = true) :
    occupied p c x = true ∨ (p.turn=c ∧ m.dst=(x,front c)) := by
  obtain ⟨z,occ⟩ := fill.mp filled
  rcases new_piece occ with old | ⟨d,e,_⟩ | ⟨d,e,_⟩
  · exact .inl (fill.mpr ⟨z,old⟩)
  · exact .inr ⟨d.symm,e.symm⟩
  · rw [←d] at e
    cases c <;> simp [back,front] at e

def cost (p : Pos) (c : Side) := count p c + (if p.royal c = (4,back c) then 0 else 1)

private theorem cannotJump {p : Pos} {k : Kind} {m : Move}
    (unique : Known p) (homeK : p.royal p.turn = (4,back p.turn))
    (ok : allowed p k m = true) (kind : k = king) : m.dst.2 ≠ front p.turn := by
  subst k
  simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at ok
  have atHome := (unique m.src ((mem_squares ..).mpr ok.1.1.1.1.1.1) p.turn ok.1.1.1.1.2).trans homeK
  have ps := ok.1.2
  simp only [pseudo,reduceCtorEq,↓reduceIte] at ps
  intro rank
  split at ps
  · simp only [castleOK,Bool.and_eq_true,decide_eq_true_eq] at ps
    have dest := ps.1.1.1.1.1.2
    rw [dest] at rank
    cases v : p.turn <;> simp [front,back,v] at rank
  · simp only [attacks,Bool.and_eq_true] at ps
    have nearRank := ps.2.2
    rw [atHome,rank] at nearRank
    cases v : p.turn <;> simp [v,back,front,near,one] at nearRank

def turns (p : Pos) (c : Side) := 2 * cost p c + (if p.turn=c then 1 else 0)

theorem charge_step {p q : Pos} {m : Move} (unique : Known p) (step : move? p m = some q)
    (c : Side) : turns q c ≤ turns p c + 1 := by
  obtain ⟨k,ok,rfl⟩ := step_iff.mp step
  have rise : count (after p k m) c ≤ count p c + 1 :=
    count_damage (show guards.Nodup by decide) m.dst.1 (by
      intro x h ne
      rcases charge h with old|⟨_,eq⟩
      · exact old
      · exact False.elim (ne (congrArg Prod.fst eq.symm)))
  have other (bad : ¬(p.turn=c ∧ m.dst.2 = front c)) : count (after p k m) c ≤ count p c := by
    apply kept_count
    intro x _ h
    rcases charge h with old|⟨eq,dst⟩
    · exact old
    · exact False.elim (bad ⟨eq,congrArg Prod.snd dst⟩)
  have side : (after p k m).turn = !p.turn := rfl
  unfold turns cost
  rw [side]
  by_cases same : p.turn=c
  · subst c
    simp only [ite_true,Bool.not_eq_self,↓reduceIte]
    by_cases homeK : p.royal p.turn = (4,back p.turn)
    · by_cases kind : k=king
      · have no := cannotJump unique homeK ok kind
        have a := other (fun y => no y.2)
        split <;> omega
      · have stay : (after p k m).royal p.turn = (4,back p.turn) := by simp [after,kind,homeK]
        simp only [stay,homeK,ite_true]
        omega
    · simp only [if_neg homeK]
      split <;> omega
  · have stay : (after p k m).royal c = p.royal c := by simp [after,Ne.symm same]
    have n := other (fun x => same x.1)
    rw [stay]
    split <;> split <;> omega

theorem charge_history {p q : Pos} {ms : List Move} (h : Known p) (game : play p ms = some q)
    (c : Side) : turns q c ≤ turns p c + ms.length := by
  induction ms generalizing p with
  | nil => simp [play] at game; subst q; simp
  | cons m ms ih =>
    rw [play] at game
    cases step : move? p m with
    | none => simp [step] at game
    | some s =>
      have tail := ih (known_step h step).1 (by simpa [step] using game)
      have head := charge_step h step c
      simp only [List.length_cons]
      omega

theorem front_bound {ms : List Move} {q : Pos} (game : play start ms = some q) :
    2 * cost q q.turn ≤ ms.length := by
  have h := charge_history known_start game q.turn
  have init : turns start q.turn ≤ 1 := by cases q.turn <;> decide +kernel
  have eq : turns q q.turn = 2 * cost q q.turn + 1 := by simp [turns]
  omega
theorem king_square {ms : List Move} {p q : Pos} (game : play p ms = some q) (c : Side)
    (h : p.royal c ∈ squares) : q.royal c ∈ squares := by
  induction ms generalizing p with
  | nil => simp [play] at game; subst q; exact h
  | cons m ms ih =>
    rw [play] at game
    cases step : move? p m with
    | none => simp [step] at game
    | some s =>
      apply ih (p:=s) (by simpa [step] using game)
      obtain ⟨k,ok,rfl⟩ := step_iff.mp step
      simp only [after]
      split
      · simp only [allowed,inside,Bool.and_eq_true,decide_eq_true_eq] at ok
        exact (mem_squares _).mpr ok.1.1.1.1.1.2
      · exact h

private theorem corner_between {a k : Sq} {x y : Nat} {c : Side}
    (b : between a k (x,back c) = true) (ha : a ∈ squares) (hk : k ∈ squares)
    (side : (x=1 ∧ y=0) ∨ (x=6 ∧ y=7)) : a=(y,back c) ∨ k=(y,back c) := by
  rcases a with ⟨af,ar⟩
  rcases k with ⟨kf,kr⟩
  cases c <;> simp [mem_squares,between,mid,back] at b ha hk ⊢ <;> arith

theorem knight_occupant {ms : List Move} {q : Pos} {x y u : Nat} (game : play start ms = some q)
    (mate : stale q = true)
    (side : (x=1 ∧ y=0 ∧ (u=0 ∨ u=2)) ∨ (x=6 ∧ y=7 ∧ (u=5 ∨ u=7)))
    (rookHere : q.board (y,back q.turn) = some (q.turn,rook))
    (knightHere : q.board (x,back q.turn) = some (q.turn,knight)) :
    occupied q q.turn u = true := by
  have mem : (x,back q.turn) ∈ squares := by
    simp [mem_squares,back]
    split <;> arith
  have dest : (u,front q.turn) ∈ squares := by
    simp [mem_squares,front]
    split <;> arith
  have move : attacks q.board q.turn knight (x,back q.turn) (u,front q.turn) = true := by
    cases q.turn <;> simp [attacks,back,front,one,two] <;> arith
  rcases knight_pinned_or_blocked mate mem knightHere with ⟨a,pin⟩|block
  · have kingIn := king_square game q.turn (by cases q.turn <;> decide)
    rcases corner_between pin.2.2.1 pin.1 kingIn
        (show (x=1 ∧ y=0) ∨ (x=6 ∧ y=7) by arith) with atA | atK
    · obtain ⟨d,z,piece,_,slide,_⟩ := pin.2.1
      rw [atA,rookHere] at piece
      simp_all
    · have k := royals_play game
      rw [atK,rookHere] at k
      simp at k
  · exact fill.mpr (friendly game mem dest knightHere move (block _ dest move))

structure Both (q : Pos) : Prop where
  leftRook : q.board (0,back q.turn) = some (q.turn,rook)
  leftKnight : q.board (1,back q.turn) = some (q.turn,knight)
  rightRook : q.board (7,back q.turn) = some (q.turn,rook)
  rightKnight : q.board (6,back q.turn) = some (q.turn,knight)

theorem four_filled {ms : List Move} {q : Pos}
    (game : play start ms = some q) (mate : stale q = true) (both : Both q) :
    count q q.turn = 4 := by
  have a := knight_occupant (u:=0) game mate (by decide) both.leftRook both.leftKnight
  have c := knight_occupant (u:=2) game mate (by decide) both.leftRook both.leftKnight
  have f := knight_occupant (u:=5) game mate (by decide) both.rightRook both.rightKnight
  have h := knight_occupant (u:=7) game mate (by decide) both.rightRook both.rightKnight
  simp [count,guards,a,c,f,h]

theorem wings_bound {ms : List Move} {q : Pos}
    (game : play start ms = some q) (mate : stale q = true) (both : Both q) :
    8 ≤ ms.length ∧ (q.royal q.turn ≠ (4,back q.turn) → 10 ≤ ms.length) := by
  have bd := front_bound game
  unfold cost at bd
  rw [four_filled game mate both] at bd
  split at bd
  · rename_i homeK; simp [homeK]; arith
  · arith

#print axioms wings_bound
end Chess.Wings
