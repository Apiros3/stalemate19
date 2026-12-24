import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Search.Survivors.SurvivorPaths

/-! Identities for strong.h, light.h, capture.h and matching.h. The sixteen
    ordinary tags are named by their home squares in the mirrored game.
    The extra promotion tag is shared by all promotion types. -/
namespace Chess.Post
open Kind Ledger Endpoint Generator.Cpp Generator.Cpp.Cover
noncomputable section

abbrev Tag := Option Sq

def alive (q : Pos) (a : Sq) := a ∈ squares ∧ Enemy q a
instance decAlive (q : Pos) (t : Sq) : Decidable (alive q t) := by unfold alive; infer_instance

def man (q : Pos) (r : Labels) (a : Sq) : Tag :=
  let o := (r (mirrorSq a)).origin
  if o.2=1 ∧ colourAt q a≠pawn then none else some o

def authentic (a : Sq) (z : Kind) : Tag → Prop
  | none => z=queen ∨ z=rook ∨ z=bishop ∨ z=knight
  | some o => o ∈ origins ∧
    ((o.2=0 ∧ z=baseKind o.1) ∨ (o.2=1 ∧ z=pawn ∧ 1≤a.2 ∧ a.2≤6))

def Mirrored (l r : Labels) : Prop := ∀ s, (l s).paid = (r (mirrorSq s)).paid ∧ mirrorSq (l s).origin = (r (mirrorSq s)).origin

theorem write_symm {l r : Labels} (h : Mirrored l r) (s t : Sq) (n a b : Nat) :
    Mirrored (write l s t n a) (write r (mirrorSq s) (mirrorSq t) n b) := by
  intro x
  by_cases atT : x=t
  · subst x; simp [write,Label.add,(h s).1,(h s).2]
  · simpa [write,atT] using h x

theorem record_symm {l r : Labels} (h : Mirrored l r)
    (roof : Nat) (p : Pos) (k : Kind) (m : Move) :
    Mirrored (record roof p l k m) (record roof (mirror p) r k (mirrorMove m)) := by
  have castle : isCastle k (mirrorMove m) = isCastle k m := rfl
  have cornerTurn : corner (mirror p).turn (short (mirrorMove m)) =
      mirrorSq (corner p.turn (short m)) := by
    change corner (!p.turn) (short m) = _
    cases p.turn <;> rfl
  have transitTurn : transit (mirror p).turn (short (mirrorMove m)) =
      mirrorSq (transit p.turn (short m)) := by
    change transit (!p.turn) (short m) = _
    cases p.turn <;> rfl
  simp only [record,cornerTurn,transitTurn,castle]
  split
  · exact write_symm (write_symm h _ _ _ _ _) _ _ _ _ _
  · exact write_symm h _ _ _ _ _

theorem mirror_trace {roof : Nat} {p q : Pos} {l out r : Labels} {ms : List Move}
    (tr : Trace roof p l ms q out) (safe : ∀ c, p.royal c ∈ squares) (sym : Mirrored l r) :
    ∃ y, Trace roof (mirror p) r (ms.map mirrorMove) (mirror q) y ∧ Mirrored out y := by
  induction tr generalizing r with
  | nil => exact ⟨r,.nil,sym⟩
  | @cons p _ l _ m _ k ok _ ih =>
    have step : move? p m = some (after p k m) := step_iff.mpr ⟨k,ok,rfl⟩
    obtain ⟨mv,bounds⟩ := mirror_step step safe
    obtain ⟨z,legal,eq⟩ := step_iff.mp mv
    have same : z=k := by
      have old := ok
      have new := legal
      simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at old new
      have src := new.1.1.1.1.2
      change mirrorBoard p.board (mirrorSq m.src)=_ at src
      rw [mirror_board,old.1.1.1.1.2] at src
      simpa [mirrorMan,mirror] using src.symm
    subst z
    obtain ⟨y,rest,agree⟩ := ih bounds (record_symm sym roof p k m)
    rw [←eq] at rest
    exact ⟨y,.cons legal rest,agree⟩

structure Persons (q : Pos) (l r : Labels) : Prop where
  good : Ledger.Valid 5 (mirror q).board r
  labor : mass 5 .labor (mirror q).board r ≤ 9
  paid : Defence.Symmetric l r
  origin : ∀ a, mirrorSq (l a).origin = (r (mirrorSq a)).origin
  share : ∃ cs, Shared cs (mirror q) r

variable {q p : Pos} {l r : Labels} {ms : List Move} {a b : Sq}

theorem persons_of_trace (tr : Trace 5 p birth ms q l) (first : p=start ∨ p=darkStart)
    (limit : ms.length ≤ 18) : ∃ r, Persons q l r := by
  have bounds : ∀ c, p.royal c ∈ squares := by
    intro c; rcases first with rfl|rfl <;> cases c <;> decide
  have init : mirror p=start ∨ mirror p=darkStart := by
    rcases first with rfl|rfl
    · exact .inr mirror_start
    · exact .inl (by rw [←mirror_start,mirror_involutive])
  obtain ⟨r,mt,agree⟩ := mirror_trace (r:=birth) tr bounds (fun _ => ⟨rfl,rfl⟩)
  have good : Ledger.Valid 5 (mirror p).board birth := by
    rcases init with a|a <;> rw [a] <;> exact initial_valid _
  obtain ⟨fin,lim⟩ := mt.labor good
  have zero : mass 5 .labor (mirror p).board birth = 0 := by
    rcases init with a|a <;> rw [a] <;> exact initial_mass 5 (by decide) .labor
  rw [zero,List.length_map] at lim
  exact ⟨r,fin,by split at lim <;> arith,fun s => (agree s).1,fun s => (agree s).2,(mt.from_start init).2⟩

theorem holder (h : alive q a) :
    (mirror q).board (mirrorSq a)=some (white,colourAt q a) := by
  obtain ⟨_,z,occ⟩ := h
  change mirrorBoard q.board (mirrorSq a)=_
  rw [mirror_board,colourAt,occ]
  rfl

theorem Persons.unique (v : Persons q l r) (ha : alive q a) (hb : alive q b)
    (eq : man q r a=man q r b) : a=b := by
  have step : mirrorSq a=mirrorSq b := by
    simp only [man] at eq
    split at eq <;> split at eq
    · next x y =>
      exact promotion_unique v.good v.labor ((mirror_mem _).mpr ha.1)
        ((mirror_mem _).mpr hb.1) (holder ha) (holder hb) x.1 y.1 x.2 y.2
    · contradiction
    · contradiction
    · exact v.good.distinct _ _ _ _ (holder ha) (holder hb) (Option.some.inj eq)
  exact (mirror_twice a).symm.trans ((congrArg mirrorSq step).trans (mirror_twice b))

theorem Persons.genuine (v : Persons q l r) (ha : alive q a) :
    authentic a (colourAt q a) (man q r a) := by
  have path := v.good.path _ _ (holder ha)
  have member := in_origins v.good (holder ha)
  have row := (white_base path).2
  unfold man; dsimp only
  split
  · next hit =>
    have nk : colourAt q a ≠ king := by
      intro k; rw [k] at path
      have := king_origin path rfl
      arith
    change colourAt q a=queen ∨ colourAt q a=rook ∨ colourAt q a=bishop ∨ colourAt q a=knight
    have no := hit.2
    cases e : colourAt q a <;> simp_all
  · next quiet =>
    refine ⟨member,?_⟩
    rcases row with x|x
    · exact .inl ⟨x,(officer_journey path x).2.1⟩
    · have eq : colourAt q a=pawn := Decidable.byContradiction (fun bad => quiet ⟨x,bad⟩)
      refine .inr ⟨x,eq,?_⟩
      rw [eq] at path
      obtain ⟨_,_,lo,hi,_⟩ := journey_pawn_travel path
      have hh := (mem_squares _).mp ha.1
      unfold mirrorSq at lo hi
      simp only [flipRank,if_pos hh.2] at lo hi
      arith

theorem Persons.promotion (v : Persons q l r) (h : alive q a) (tag : man q r a=none) :
    5 ≤ (l a).paid := by
  have promo : (r (mirrorSq a)).origin.2=1 ∧ colourAt q a≠pawn := by
    dsimp only [man] at tag
    split at tag
    · assumption
    · contradiction
  rw [v.paid]
  have fee := journey_promotion (v.good.path _ _ (holder h)) promo.1 promo.2
  arith

#print axioms Persons.unique
#print axioms Persons.genuine
end
end Chess.Post
