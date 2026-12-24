import Stalemate.Search.Captures.PeelMoves
namespace Chess.Cpp.Deaths
open Kind Ledger Groups

variable {d : Table} {p q : Pos} {l out : Labels} {ms : List Move}
  {pending : Option Bool} {r : Residual} {c : Side}

/-- If the reverse tests fail, every retained identity is stationary
    throughout this suffix and there can be no outstanding castle in it. -/
theorem stationary_suffix (h : Plans pending p l ms q out) (legal : LegalMask d r q out)
    (endGood : Valid 5 q.board out) (cap : mass 5 .labor q.board out ≤ 9)
    (g : Valid 5 p.board l) (clean : Pristine p l)
    (aligned : Aligned d pending) (share : Shared (played d pending) p l)
    (tracks : Tracks d pending p l) (geom : Geometry d) (chosen : Selected d q out)
    (stuck : ¬PeelOrdinary d r q out) (wait : ¬PeelCastle d r q out) :
    Present r q out p l ∧ (r.castle=true → pending=none) := by
  induction h with
  | nil => exact ⟨fun s z held => ⟨held.2.2,rfl⟩,fun _ => rfl⟩
  | @cons p q l out m ms k rem ok tail ih =>
    have shields := selection (.cons ok tail) g clean aligned share chosen
    have you := shared_step g clean share ok
    rw [played_next aligned ok tail.permitted] at you
    obtain ⟨present,zero⟩ := ih legal endGood cap (valid_step g ok) (pristine_step clean ok)
      (aligned.next ok tail.permitted) you (tracks.step geom g clean ok aligned shields)
      chosen stuck wait
    refine ⟨rewind legal endGood cap g clean ok aligned share tracks tail.permitted
      present stuck wait,?_⟩
    intro due
    unfold earlier
    split
    · next yes =>
      exact (wait (peel_castle g clean ok yes.1 yes.2
        (aligned.castle yes.1 yes.2) present due)).elim
    · exact zero due

/- Every held piece lies on the board. Restrict the reverse tests to those
   squares and the six possible piece kinds before deciding them. -/
namespace FiniteTests

private def pieceKinds : List Kind := [pawn,knight,bishop,rook,queen,king]

private theorem member_pieceKinds (z : Kind) : z ∈ pieceKinds := by
  cases z <;> simp [pieceKinds]

scoped instance (p : Kind → Prop) [DecidablePred p] : Decidable (∃ k, p k) :=
  decidable_of_iff (∃ k ∈ pieceKinds, p k)
    ⟨fun ⟨k,_,h⟩ => ⟨k,h⟩,fun ⟨k,h⟩ => ⟨k,member_pieceKinds k,h⟩⟩

scoped instance (p : Kind → Prop) [DecidablePred p] : Decidable (∀ k, p k) :=
  decidable_of_iff (∀ k ∈ pieceKinds, p k)
    ⟨fun h k => h k (member_pieceKinds k),fun h k _ => h k⟩

scoped instance (r : Residual) (q : Pos) (s : Sq) (z : Kind) :
    Decidable (Held r q s z) := by unfold Held; infer_instance
scoped instance (r : Residual) (q : Pos) (s : Sq) :
    Decidable (NoMan r q s) := by unfold NoMan; infer_instance
scoped instance (d : Table) (l : Labels) (s : Sq) :
    Decidable (Active d l s) := by unfold Active; infer_instance
scoped instance (z : Kind) (s t : Sq) :
    Decidable (CanTravel z s t) := by unfold CanTravel OfficerStep; infer_instance
scoped instance (d : Table) (r : Residual) (q : Pos) (a : Sq) (z : Kind) (t : Sq) :
    Decidable (Predecessor d r q a z t) := by unfold Predecessor; infer_instance
scoped instance (cs : Option Bool) (s : Sq) :
    Decidable (Strip cs s) := by unfold Strip; infer_instance
scoped instance (d : Table) (r : Residual) (q : Pos) (l : Labels) :
    Decidable (PeelCastle d r q l) :=
  decidable_of_iff (r.castle=true ∧ ∀ s ∈ squares, ∀ z, Held r q s z →
      (involved d.mode (l s).origin=true ∧ s=refSquare d.mode (l s).origin ∧
       ¬Active d l s) ∨ (involved d.mode (l s).origin=false ∧ ¬Strip d.mode s))
    ⟨fun ⟨b,h⟩ => ⟨b,fun s z y => h s y.1 z y⟩,fun ⟨b,h⟩ => ⟨b,fun s _ => h s⟩⟩
scoped instance (d : Table) (r : Residual) (q : Pos) (l : Labels) :
    Decidable (PeelOrdinary d r q l) :=
  decidable_of_iff (∃ s ∈ squares, ∃ z, Held r q s z ∧ Active d l s ∧
      Predecessor d r q (l s).origin z s)
    ⟨fun ⟨s,_,rest⟩ => ⟨s,rest⟩,fun ⟨s,z,h,rest⟩ => ⟨s,h.1,z,h,rest⟩⟩

scoped instance (d : Table) (r : Residual) (q : Pos) (l : Labels) :
    Decidable (Outstanding d r q l) :=
  decidable_of_iff (r.castle=true ∨ ∃ s ∈ squares, ∃ z, Held r q s z ∧ Active d l s)
    ⟨fun h => h.imp_right (fun ⟨s,_,z,t⟩ => ⟨s,z,t⟩),
      fun h => h.imp_right (fun ⟨s,z,t⟩ => ⟨s,t.1.1,z,t⟩)⟩

end FiniteTests
open scoped FiniteTests

/-- Any nonempty residual mask affords a reverse ordinary move or
    removal of the castling pair. The argument is independent of which
    successful tests the greedy scan has already accepted. -/
theorem progress (h : Plans d.mode {start with turn:=c} birth ms q out)
    (turn : q.turn=white) (limit : ms.length/2 ≤ 9)
    (geom : Geometry d) (chosen : Selected d q out)
    (legal : LegalMask d r q out) (left : Outstanding d r q out) :
    PeelCastle d r q out ∨ PeelOrdinary d r q out := by
  have g : Valid 5 ({start with turn:=c} : Pos).board birth := initial_valid 5
  have share : Shared (played d d.mode) {start with turn:=c} birth := by
    have zero : played d d.mode=none := by unfold played; cases d.mode <;> rfl
    rw [zero];exact shared_start
  obtain ⟨valid,_,upper⟩ := history h.trace g turn
  have cap : mass 5 .labor q.board out ≤ 9 := by
    specialize upper .labor
    have emp : mass 5 .labor ({start with turn:=c} : Pos).board birth=0 :=
      initial_mass 5 (by decide) .labor
    rw [emp,budget] at upper
    omega
  apply Decidable.byContradiction
  intro no
  obtain ⟨prior,zero⟩ := stationary_suffix h legal valid cap g pristine_start (.inr rfl)
    share (start_tracks geom g rfl) geom chosen (fun move => no (.inr move))
    (fun castle => no (.inl castle))
  rcases left with active|⟨s,z,held,paid⟩
  · exact legal.castleOn active (zero active)
  · have tag := (prior s z held).2
    simp [Active,←tag,birth] at paid

def stripPair (r : Residual) (d : Table) (out : Labels) :=
  {r with castle:=false, keep:=fun s => r.keep s && !involved d.mode (out s).origin}

theorem strip_legal (legal : LegalMask d r q out) :
    LegalMask d (stripPair r d out) q out := by
  have held {s z} (live : Held (stripPair r d out) q s z) : Held r q s z :=
    ⟨live.1,((Bool.and_eq_true ..).mp live.2.1).1,live.2.2⟩
  refine ⟨fun _ _ live => legal.unpromoted _ _ (held live),
    fun bad => by contradiction,?_,fun _ _ live => legal.budget _ _ (held live)⟩
  intro s z live hit
  have ok := live.2.1
  simp [stripPair,hit] at ok

/-- The C++ before==moving test is still safe when a pass starts by
    clearing the castle. If a move remains, that pass must peel one. -/
theorem after_castle (h : Plans d.mode {start with turn:=c} birth ms q out)
    (turn : q.turn=white) (limit : ms.length/2 ≤ 9)
    (geom : Geometry d) (chosen : Selected d q out)
    (legal : LegalMask d r q out) (grant : PeelCastle d r q out)
    (left : ∃ s z, Held r q s z ∧ Active d out s) :
    PeelOrdinary d (stripPair r d out) q out := by
  obtain ⟨s,z,held,move⟩ := left
  have no : involved d.mode (out s).origin=false := by
    rcases grant.2 s z held with info|clear
    · exact (info.2.2 move).elim
    · exact clear.1
  have rem : Held (stripPair r d out) q s z :=
    ⟨held.1,by simp [stripPair,held.2.1,no],held.2.2⟩
  have step := progress h turn limit geom chosen (strip_legal legal)
    (.inr ⟨s,z,rem,move⟩)
  exact step.resolve_left (fun impossible => by cases impossible.1)

#print axioms progress
#print axioms after_castle
end Chess.Cpp.Deaths
