import Stalemate.Tactic.ConstructiveOmega
import Stalemate.Generation.Filters.FilterPass
namespace Chess.Post
open Ledger Endpoint Generator.Cpp Cpp Cpp.Deaths Cpp.Survivor Kind
noncomputable section
attribute [local irreducible] levels

def home (cs : Option Bool) (tg : Targets) (t : Sq) : Prop :=
  (t ∈ origins ∧ tg t=none) ∨
  ∃ sh, cs=some sh ∧ tg (corner white sh)=none ∧ t=transit white sh

instance decHome (cs : Option Bool) (tg : Targets) (t : Sq) : Decidable (home cs tg t) := by
  unfold home; infer_instance

def discount (cs : Option Bool) (tg : Targets) : Surface :=
  ⟨fun _ => false,fun t => if home cs tg t then 0 else 1⟩

variable {cs : Option Bool} {tg : Targets} {s t a : Sq} {ms : List Move}
  {q p : Pos} {l out : Labels} {n : Nat} {st : GState} {sub : List Sq}

theorem home_low (h : home cs tg t) : t.2 ≤ 1 := by
  rcases h with ⟨mem,_⟩|⟨sh,_,_,rfl⟩
  · rcases (birth_row mem).2 with e|e <;> arith
  · cases sh <;> decide

theorem discount_high (h : 2≤t.2) : (discount cs tg).death t=1 := by
  have no : ¬home cs tg t := fun hh => Nat.not_le_of_gt h (home_low hh)
  simp [discount,no]

theorem zero_ref (ha : a ∈ origins)
    (eq : (cppPaths.empty cs).reach a s=0) : s=refSquare cs a := by
  rw [Deaths.Table.reach] at eq
  split at eq
  · next pawnAt =>
    simp only [distance,pawnTravel,deltaCoord,pawnAt] at eq
    have same : s=a := by
      apply Prod.ext <;> split at eq
      all_goals first | arith | split at eq <;> arith
    subst s
    cases cs with
    | none => rfl
    | some sh =>
      have ne : a ≠ (4,0) := by rintro rfl; contradiction
      have other : a ≠ corner white sh := by rintro rfl; cases sh <;> contradiction
      simp [refSquare,ne,other]
  · have z := frontier (n:=0) (m:=9) (a:=refSquare cs a) (s:=s)
        (edge:=edgeOK (fun _ _ => false) a) (by decide) eq (by decide)
    rw [levels] at z; split at z <;> first | assumption | contradiction

theorem writes_home (kept : tg (4,0)≠none) :
    Writes (discount cs tg) tg (cppPaths.empty cs) 9 := by
  constructor
  · intro i mem gone t _ _ _
    by_cases z : (cppPaths.empty cs).reach i t=0
    · have eq := zero_ref mem z
      have hit : home cs tg t := by
        cases cs with
        | none => exact .inl (by rw [eq]; exact ⟨mem,gone⟩)
        | some sh =>
          have ne : i≠(4,0) := by rintro rfl; contradiction
          by_cases rook : i=corner white sh
          · exact .inr ⟨sh,rfl,rook ▸ gone,by rw [eq,refSquare,if_neg ne,if_pos rook]⟩
          · simp [refSquare,ne,rook] at eq
            subst t; exact .inl ⟨mem,gone⟩
      simp [discount,hit]
    · simp only [discount]; split <;> arith
  · intro i _ _ _ _ x _ _
    simp only [discount]; split <;> arith

private theorem no_walls (tr : Trace 5 p l ms q out) :
    Walls (discount cs tg) p ms := by
  induction tr with
  | nil => exact .nil (by intro _ _ e; contradiction)
  | cons ok _ ih => exact .cons (by intro _ _ e; contradiction) ok ih

theorem home_path (pl : Plans cs (startAt n) birth ms q l)
    (limit : ms.length ≤ 18) (h : ThroughPlans q l cs st sub) :
    Corridor (discount cs (actual q l)) (startAt n) birth ms := by
  have v := h.actual.ok.valid
  have term := h.actual.mate
  have ag : Agrees (actual q l) q l := fun _ _ => rfl
  have key := ag.loc v (term.bounds white) (term.royals white)
  rw [royal_origin v term] at key
  have kept : actual q l (4,0)≠none := by rw [key]; simp
  have named : AllNamed (actual q l) q l := by
    intro t ht z own
    rw [ag.loc v ht own]; simp
  have budget := pl.labor_budget (initial_valid _) term.whiteTurn (actual q l)
  rw [labor_zero,labor_final named] at budget
  have nonneg := Keys.spend_le v h.share
  exact Deaths.corridor (d:=cppPaths.empty cs) (c:=startSide n) pl ag.ends kept
    (no_walls pl.trace) (initial_screens (d:=cppPaths.empty cs) (c:=startSide n)
      pl (by intro _ _ _ _ x; contradiction)) (built _ _) (writes_home kept)
    (by change sumConsumes (actual q l) (startAt n) birth ms ≤ 9; arith) (by decide)

def ticket (o : Sq) (k : Kind) : Tag :=
  if (mirrorSq o).2=1 ∧ k≠pawn then none else some (mirrorSq o)

def sheet (f : Metric) (s : Sq) (k : Kind) (o : Sq) :=
  f.cost s k (ticket o k)

theorem fare_sheet (v : Persons q l out) (f : Metric) (s : Sq) :
    Fare f q out s = (sheet f s (Cover.colourAt q s) (l s).origin:Int) := by
  simp only [Fare,sheet,man,ticket,v.origin]

#print axioms home_path
end
end Chess.Post
