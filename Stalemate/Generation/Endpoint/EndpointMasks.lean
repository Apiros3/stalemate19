import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Endpoint.Screen

/-! Logical version of the three endpoint constraints called front,
    attacked and required by the placement search. No hypothesis about
    the order in which friendly survivors are enumerated is needed. -/
namespace Chess.Endpoint
open Kind

def Nearby (z : Kind) (s t : Sq) : Prop :=
  attacks (fun _ => none) white z s t = true ∧ (z=knight ∨ Near s t)

def Slanted (k s : Sq) : Prop := k.1 ≠ s.1 ∧ k.2 ≠ s.2

def MayIgnore (occ : Sq → Prop) (k s : Sq) (z : Kind) : Prop :=
  Screen occ k s ∧ z ≠ queen ∧ (z=rook → Slanted k s) ∧ (z=bishop → ¬Slanted k s)

instance decNear (a b : Sq) : Decidable (Near a b) := by unfold Near; infer_instance
instance decScreen (p : Sq → Prop) [DecidablePred p] (a b : Sq) : Decidable (Screen p a b) := by
  unfold Screen
  infer_instance
instance decNearby (z : Kind) (a b : Sq) : Decidable (Nearby z a b) := by unfold Nearby; infer_instance
instance decMay (p : Sq → Prop) [DecidablePred p] (k s : Sq) (z : Kind) :
    Decidable (MayIgnore p k s z) := by unfold MayIgnore Slanted; infer_instance
instance decKindExists (P : Kind → Prop) [DecidablePred P] : Decidable (∃ z, P z) :=
  decidable_of_iff (∃ z ∈ [pawn,knight,bishop,rook,queen,king], P z)
    ⟨fun ⟨z,_,h⟩ => ⟨z,h⟩,fun ⟨z,h⟩ => ⟨z,by cases z <;> decide,h⟩⟩
instance decKindAll (P : Kind → Prop) [DecidablePred P] : Decidable (∀ z, P z) :=
  decidable_of_iff (∀ z ∈ [pawn,knight,bishop,rook,queen,king], P z)
    ⟨fun h z => h z (by cases z <;> decide),fun h z _ => h z⟩
instance decEnemy (p : Pos) (s : Sq) : Decidable (Enemy p s) := by unfold Enemy; infer_instance


private theorem needsNoRay {s t : Sq} (h : Near s t) (b : Board) : clear b s t = true := by
  apply (clear_iff ..).mpr
  intro u _ midline
  simp only [between,mid,decide_eq_true_eq] at midline
  unfold Near at h
  rcases midline with g|g|g|g <;> arith

theorem Nearby.reach {z : Kind} {s t : Sq} (h : Nearby z s t) (b : Board) :
    attacks b white z s t = true := by
  obtain ⟨path,move⟩ := h
  rcases move with rfl|adj
  · exact path
  · have c := needsNoRay adj b
    cases z <;> simp only [attacks,c,Bool.and_true,Bool.and_eq_true] at path ⊢
    all_goals first | exact path | exact ⟨path.1,path.2.1⟩

theorem Terminal.possibleOfficerPin {p : Pos} (h : Terminal p) {occ : Sq → Prop}
    (part : Partial p occ) {s a : Sq} {z : Kind} (hs : s ∈ squares)
    (piece : p.board s = some (white,z)) (np : z ≠ pawn) (nk : z ≠ king)
    (pin : AbsolutePin p s a) : MayIgnore occ (p.royal white) s z := by
  have here : p.board s = some (p.turn,z) := by rw [h.whiteTurn]; exact piece
  obtain ⟨nq,r,b⟩ := pin_incompatible h.mate hs here np nk pin
  have seg := pin.2.2.1
  rw [h.whiteTurn] at seg
  refine ⟨h.screen part hs pin,nq,?_,?_⟩
  · intro eq
    have line := r eq
    simp only [between,mid,orth,decide_eq_true_eq,decide_eq_false_iff_not,Slanted] at seg line ⊢
    rcases seg with g|g|g|g <;> arith
  · intro eq
    have line := b eq
    simp only [between,mid,diag,decide_eq_true_eq,decide_eq_false_iff_not,Slanted] at seg line ⊢
    rcases seg with g|g|g|g <;> arith

theorem Terminal.neighbor {p : Pos} (h : Terminal p) {occ : Sq → Prop}
    (part : Partial p occ) {s t : Sq} {z : Kind} (hs : s ∈ squares) (ht : t ∈ squares)
    (piece : p.board s = some (white,z)) (np : z ≠ pawn) (nk : z ≠ king)
    (need : ¬MayIgnore occ (p.royal white) s z) (near : Nearby z s t) :
    Friendly p t := by
  have here : p.board s = some (p.turn,z) := by rw [h.whiteTurn]; exact piece
  have hit := near.reach p.board
  have step : attacks p.board p.turn z s t = true := by rw [h.whiteTurn]; exact hit
  have no : canLand p t ≠ true := by
    intro free
    obtain ⟨a,pin,_⟩ := officer_pin h.mate hs ht here np nk step free
    exact need (h.possibleOfficerPin part hs piece np nk pin)
  cases atT : p.board t with
  | none => exact (no (by simp [canLand,atT])).elim
  | some v =>
    obtain ⟨c,k⟩ := v
    cases c
    · have nk' : k ≠ king := by intro eq; subst k; exact h.kingSafe hs ht piece hit atT
      exact (no (by simp [canLand,h.whiteTurn,white,nk',atT])).elim
    · exact ⟨k,atT⟩

/-- An enumeration branch has assigned some friendly occupants. The
    predicate shown can omit pieces, including promoted survivors whose
    final mobility is deliberately ignored in the smaller C++ test. -/
structure Placement (p : Pos) where
  occ : Sq → Prop
  shown : Sq → Kind → Prop
  partialOcc : Partial p occ
  located : ∀ s z, shown s z → s ∈ squares ∧ occ s ∧ p.board s = some (white,z)

  occDec : DecidablePred occ
  shownDec : ∀ s, DecidablePred (shown s)

attribute [instance] Placement.occDec Placement.shownDec


namespace Placement
variable {p : Pos} (m : Placement p)

def Front (t : Sq) : Prop :=
  ¬m.occ t ∧ ∃ s, m.shown s pawn ∧ t=ahead s ∧
    (¬Screen m.occ (p.royal white) s ∨ (p.royal white).1=s.1)

def Attacked (t : Sq) : Prop :=
  ∃ s, m.shown s pawn ∧ ¬Screen m.occ (p.royal white) s ∧
    t.2=s.2+1 ∧ one s.1 t.1 = true

def Required (t : Sq) : Prop :=
  ¬m.occ t ∧ t ∈ squares ∧
  ((∃ s z, m.shown s z ∧ z≠pawn ∧ z≠king ∧
      ¬MayIgnore m.occ (p.royal white) s z ∧ Nearby z s t) ∨
    (m.Front t ∧ m.Attacked t))

instance decFront (t : Sq) : Decidable (m.Front t) :=
  decidable_of_iff (¬m.occ t ∧ ∃ s ∈ squares, m.shown s pawn ∧ t=ahead s ∧
    (¬Screen m.occ (p.royal white) s ∨ (p.royal white).1=s.1))
    (and_congr Iff.rfl ⟨fun ⟨s,_,h⟩ => ⟨s,h⟩,fun ⟨s,h⟩ => ⟨s,(m.located s _ h.1).1,h⟩⟩)

instance decAttacked (t : Sq) : Decidable (m.Attacked t) :=
  decidable_of_iff (∃ s ∈ squares, m.shown s pawn ∧ ¬Screen m.occ (p.royal white) s ∧
    t.2=s.2+1 ∧ one s.1 t.1 = true)
    ⟨fun ⟨s,_,h⟩ => ⟨s,h⟩,fun ⟨s,h⟩ => ⟨s,(m.located s _ h.1).1,h⟩⟩

instance decRequired (t : Sq) : Decidable (m.Required t) :=
  decidable_of_iff (¬m.occ t ∧ t ∈ squares ∧
    ((∃ s ∈ squares, ∃ z, m.shown s z ∧ z≠pawn ∧ z≠king ∧
      ¬MayIgnore m.occ (p.royal white) s z ∧ Nearby z s t) ∨ (m.Front t ∧ m.Attacked t)))
    (and_congr Iff.rfl (and_congr Iff.rfl (or_congr
      ⟨fun ⟨s,_,h⟩ => ⟨s,h⟩,fun ⟨s,z,h⟩ => ⟨s,(m.located s z h.1).1,z,h⟩⟩ Iff.rfl)))


theorem occupied (h : Terminal p) {t : Sq} (front : m.Front t) :
    t ∈ squares ∧ (Friendly p t ∨ Enemy p t) := by
  obtain ⟨_,s,pawnAt,rfl,screen⟩ := front
  obtain ⟨hs,_,piece⟩ := m.located s pawn pawnAt
  have r := h.pawns s hs piece
  refine ⟨(mem_squares _).mpr ⟨((mem_squares _).mp hs).1,by simp [ahead]; arith⟩,?_⟩
  by_cases own : Friendly p (ahead s)
  · exact .inl own
  right
  apply h.blocker hs piece own
  rintro ⟨a,pin,ne⟩
  rcases screen with no|eq
  · exact no (h.screen m.partialOcc hs pin)
  · exact ne eq.symm

theorem no_enemy (h : Terminal p) {t : Sq} (ht : t ∈ squares) (hit : m.Attacked t) :
    ¬Enemy p t := by
  intro enemy
  obtain ⟨s,shown,no,rank,file⟩ := hit
  obtain ⟨hs,_,piece⟩ := m.located s pawn shown
  obtain ⟨a,pin,_⟩ := h.capture_pin hs ht piece rank file enemy
  exact no (h.screen m.partialOcc hs pin)

theorem compulsory (h : Terminal p) {t : Sq} (req : m.Required t) :
    ¬m.occ t ∧ Friendly p t := by
  obtain ⟨out,ht,reasons⟩ := req
  refine ⟨out,?_⟩
  rcases reasons with ⟨s,z,shown,np,nk,need,step⟩|⟨front,hit⟩
  · obtain ⟨hs,_,atS⟩ := m.located s z shown
    exact h.neighbor m.partialOcc hs ht atS np nk need step
  · exact ((m.occupied h front).2).resolve_right (m.no_enemy h ht hit)

theorem complete (h : Terminal p) (all : ∀ t, Friendly p t → m.occ t) :
    (∀ t, ¬m.Required t) ∧ (∀ t, m.Front t → Enemy p t) := by
  constructor
  · intro t req
    obtain ⟨out,own⟩ := m.compulsory h req
    exact out (all _ own)
  · intro t front
    exact ((m.occupied h front).2).resolve_left (fun own => front.1 (all _ own))

end Placement

/-- Every normalized legal stalemate supplies these obligations at *every*
    partial placement. They therefore apply also to the first compulsory
    square selected by any fixed enumeration order. -/
theorem obligations {p q : Pos} {ms : List Move}
    (init : p=start ∨ p=darkStart) (run : play p ms = some q)
    (turn : q.turn=white) (mate : stale q = true) (m : Placement q) :
    (∀ t, m.Required t → ¬m.occ t ∧ Friendly q t) ∧
    (∀ t, m.Front t → t ∈ squares ∧ (Friendly q t ∨ Enemy q t)) ∧
    (∀ t ∈ squares, m.Attacked t → ¬Enemy q t) ∧
    ((∀ t, Friendly q t → m.occ t) →
      (∀ t, ¬m.Required t) ∧ (∀ t, m.Front t → Enemy q t)) := by
  have h := terminal init run turn mate
  exact ⟨fun _ => m.compulsory h,fun _ => m.occupied h,fun _ => m.no_enemy h,m.complete h⟩

#print axioms obligations
end Chess.Endpoint
