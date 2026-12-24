import Stalemate.Search.Captures.PeelAllowance
import Stalemate.Generation.Keys.KeyFacts
namespace Chess.Cpp.Deaths
open Kind Ledger Groups

variable {d : Table} {p q : Pos} {l out : Labels} {ms : List Move}
  {pending : Option Bool} {r : Residual} {c : Side} {tg : Targets}
  {extra : Sq → Bool} {a s : Sq} {left : Nat} {z : Kind}

theorem pawn_home {b : Label} (h : Journey 5 s (white,pawn) b)
    (row : s.2=1) : b.paid=0 := by
  generalize eq : (white,pawn)=u at h
  cases h with
  | initial => rfl
  | @moved p k m t prior ok =>
    have side : p.turn=white := (Prod.mk.inj eq).1.symm
    have typ : bornKind p k m=pawn := (Prod.mk.inj eq).2.symm
    have kp := stays_pawn ok typ
    subst k
    rw [side] at prior
    have low := (journey_pawn_travel prior).2.2.1
    have step := pawn_progresses ok side
    omega
  | joint => simp at eq

def Moving (d : Table) (extra : Sq → Bool) (a s : Sq) :=
  refSquare d.mode a≠s ∨ lane d.mode a=true ∨ extra a=true

theorem target_named (v : Valid 5 q.board out) (ends : EndsAt tg q out)
    (hs : s ∈ squares) (occ : q.board s=some (white,z))
    (named : tg (out s).origin≠none) : tg (out s).origin=some ⟨s,z⟩ := by
  cases req : tg (out s).origin with
  | none => contradiction
  | some goal =>
    obtain ⟨t,y⟩ := goal
    have found := ends _ (in_origins v occ) _ req
    rw [findWhite_exact v hs occ] at found
    have eq : (s,z)=(t,y) := Option.some.inj found
    cases eq
    rfl

theorem moving_exact (h : Plans d.mode {start with turn:=c} birth ms q out)
    (ends : EndsAt tg q out) (turn : q.turn=white) (limit : ms.length/2 ≤ 9)
    (geom : Geometry d) (chosen : Selected d q out)
    (hs : s ∈ squares) (occ : q.board s=some (white,z))
    (named : tg (out s).origin≠none) (plain : (out s).origin.2=1 → z=pawn) :
    Active d out s ↔ Moving d (actualExtra d.mode tg out) (out s).origin s := by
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
  have req := target_named valid ends hs occ named
  have bounds := previous_bounds (pending:=none) valid (d:=d) sh track occ
    (.inl rfl) rfl plain (paid_max valid cap hs occ)
  have le := sum_reference sh occ
  unfold Active Moving
  constructor
  · intro pos
    by_cases home : refSquare d.mode (out s).origin=s
    · by_cases forced : lane d.mode (out s).origin=true
      · exact .inr (.inl forced)
      · rcases (birth_row (in_origins valid occ)).2 with row|row
        · exact .inr (.inr (by simp [actualExtra,forced,row,req,home,pos]))
        · have fixed : involved d.mode (out s).origin=false := by
            cases d.mode with
            | none => rfl
            | some sh =>
              rw [involved,decide_eq_false_iff_not]
              rintro (same|same) <;> rw [same] at row <;> contradiction
          rw [(original_ref fixed).1] at home
          have rank : s.2=1 := by rw [←home];exact row
          rw [plain row] at occ
          have zero := pawn_home (valid.path _ _ occ) rank
          omega
    · exact .inl home
  · intro yes
    apply Decidable.byContradiction
    intro no
    have same := bounds.2 (by omega)
    have held : Frozen d.mode q out (out s).origin := by
      unfold Frozen
      rw [←same]
      exact ⟨_,occ,rfl,by omega⟩
    rcases yes with diff|hit|moved
    · exact diff same.symm
    · exact force _ hit held
    · exact actual_departed _ _ _ _ _ moved held

/-- Nonmoving home men form the fixed obstacle set. A castled king
    retained at its reference square additionally screens its own rook.
    Neither a man itself nor a promoted pawn is a blocker for its walk. -/
def Home (mode : Option Bool) (tg : Targets) (extra : Sq → Bool) (a : Sq) :=
  a ∈ origins ∧ lane mode a=false ∧ extra a=false ∧
  ∃ z, tg a=some ⟨refSquare mode a,z⟩ ∧ (a.2=1 → z=pawn)

def HomeRule (d : Table) (tg : Targets) (extra : Sq → Bool) :=
  ∀ a ∈ origins, ∀ u ∈ squares, d.obstacle a u=true →
    ∃ b, b≠a ∧ Home d.mode tg extra b ∧ u=refSquare d.mode b ∧
      (involved d.mode b=true → involved d.mode a=true)

theorem chosen_home (h : Plans d.mode {start with turn:=c} birth ms q out)
    (ends : EndsAt tg q out) (_geom : Geometry d)
    (rule : HomeRule d tg (actualExtra d.mode tg out)) :
    Selected d q out := by
  have g : Valid 5 ({start with turn:=c} : Pos).board birth := initial_valid 5
  have share : Shared (played d d.mode) {start with turn:=c} birth := by
    have zero : played d d.mode=none := by unfold played; cases d.mode <;> rfl
    rw [zero];exact shared_start
  have follow {pending p l moves} (pl : Plans pending p l moves q out)
      (v : Valid 5 p.board l) (clean : Pristine p l) (al : Aligned d pending)
      (sh : Shared (played d pending) p l) : Valid 5 q.board out ∧ Shared d.mode q out := by
    clear h ends rule
    induction pl with
    | nil => exact ⟨v,sh⟩
    | cons ok tail ih =>
      have next := shared_step v clean sh ok
      rw [played_next al ok tail.permitted] at next
      exact ih (valid_step v ok) (pristine_step clean ok) (al.next ok tail.permitted) next
  obtain ⟨valid,sh⟩ := follow h g pristine_start (.inr rfl) share
  intro a ha u hu tag
  obtain ⟨b,ne,⟨hb,openLane,excluded,z,req,plain⟩,dest,partner⟩ := rule a ha u hu tag
  obtain ⟨hs,occ,id⟩ := findWhite_info (ends _ hb _ req)
  refine ⟨b,ne,⟨z,occ,id,?_⟩,dest,partner⟩
  have lo := sum_reference sh occ
  rw [id] at lo
  dsimp only at lo
  rcases (birth_row hb).2 with row|row
  · simp [actualExtra,req,openLane,row] at excluded
    omega
  · rw [plain row] at occ
    have fixed : involved d.mode b=false := by
      cases d.mode with
      | none => rfl
      | some sh =>
        rw [involved,decide_eq_false_iff_not]
        rintro (same|same) <;> rw [same] at row <;> contradiction
    obtain ⟨home,zero⟩ := original_ref fixed
    rw [zero]
    exact pawn_home (valid.path _ _ occ) (by rw [home];exact row)

#print axioms moving_exact
#print axioms chosen_home
end Chess.Cpp.Deaths
