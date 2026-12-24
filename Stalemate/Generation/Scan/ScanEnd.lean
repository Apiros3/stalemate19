import Stalemate.Generation.Scan.ScanKing
import Stalemate.Generation.Placement.PlanGuards

/-! Bounded quantifiers for the endpos loop, including the pin subsets.
    A pawn is located by its origin, so its successor belongs to a finite
    list even on malformed inputs. -/
namespace Chess.Generator.Scan.Run
open Kind Ledger Endpoint Reconstruct Branch Cpp

def loc (x : Run) (i : Sq) := Keys.dest (x.s.output i)
def ends (x : Run) := origins.map x.loc
def fronts (x : Run) := x.ends.map ahead

private theorem onList (p : Sq → Prop) (xs : List Sq) (w : ∀ s, p s → s ∈ xs) :
    (∃ s ∈ xs, p s) ↔ ∃ s, p s := ⟨fun ⟨s,_,h⟩ => ⟨s,h⟩,fun ⟨s,h⟩ => ⟨s,w s h,h⟩⟩

theorem ends_mem {x : Run} {t : Sq} (h : pawnOn x.s t) : t ∈ x.ends := by
  obtain ⟨i,⟨mem,_,eq⟩,_⟩ := h
  exact List.mem_map.mpr ⟨i,mem,eq⟩

variable (x : Run) (k t : Sq) (z : Kind) (sub : List Sq)

scoped instance dIssued (s : State) (i t : Sq) : Decidable (issued s i t) :=
  by unfold issued; infer_instance
scoped instance dPawn (s : State) (t : Sq) : Decidable (pawnOn s t) :=
  decidable_of_iff (∃ i ∈ origins, issued s i t ∧ i.2=1 ∧ s.output i < 64)
    (onList _ _ (fun _ h => h.1.1))
scoped instance dExposed : Decidable (exposed x.s t z) := by unfold exposed; infer_instance
scoped instance dAskO : Decidable (askOfficer x.s t) :=
  decidable_of_iff (∃ i ∈ origins, issued x.s i t ∧ i.2=0 ∧ x.s.maybe t ∧ exposed x.s t (baseKind i.1))
    (onList _ _ (fun _ h => h.1.1))
scoped instance dAskP : Decidable (askPromo x.s t z) :=
  decidable_of_iff (∃ i ∈ origins, issued x.s i t ∧ i.2=1 ∧ 64 ≤ x.s.output i ∧
    Keys.piece i (x.s.output i)=z ∧ exposed x.s t z) (onList _ _ (fun _ h => h.1.1))

def kinds := [pawn,knight,bishop,rook,queen,king]
theorem all_kinds (a : Kind) : a ∈ kinds := by cases a <;> decide
scoped instance dAsk : Decidable (ask x.s t) :=
  decidable_of_iff (askOfficer x.s t ∨ ∃ a ∈ kinds, askPromo x.s t a)
    (or_congr Iff.rfl ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,all_kinds a,h⟩⟩)
scoped instance dTop : Decidable (top x.s t) := by unfold top; infer_instance
scoped instance dPot : Decidable (pot x.s k t) := by unfold pot; infer_instance
scoped instance dChoice : Decidable (choice x.s k t) := by unfold choice; infer_instance
scoped instance dBlock : DecidablePred (block x.s sub) := fun u =>
  decidable_of_iff (∃ t ∈ x.ends, top x.s t ∧ t ∉ sub ∧ u=ahead t)
    (onList _ _ (fun _ h => ends_mem h.1.1))
scoped instance dMust : DecidablePred (mustBlock x.s k) := fun u =>
  decidable_of_iff (∃ t ∈ x.ends, top x.s t ∧ ¬choice x.s k t ∧ u=ahead t)
    (onList _ _ (fun _ h => ends_mem h.1.1))
def dThreats (p : Mask) [DecidablePred p] (hp : ∀ u, p u → u ∈ x.fronts) :
    Decidable (threats x.s p t) :=
  decidable_of_iff (pawnOn x.s t ∧ ∃ u ∈ x.fronts, p u ∧ u.2=t.2+1 ∧ one t.1 u.1=true)
    (and_congr Iff.rfl (onList _ _ (fun u h => hp u h.1)))
scoped instance dThreatsBlock : Decidable (threats x.s (block x.s sub) t) :=
  dThreats x t _ (by rintro _ ⟨u,h,_,rfl⟩; exact List.mem_map.mpr ⟨u,ends_mem h.1,rfl⟩)
scoped instance dThreatsMust : Decidable (threats x.s (mustBlock x.s k) t) :=
  dThreats x t _ (by rintro _ ⟨u,h,_,rfl⟩; exact List.mem_map.mpr ⟨u,ends_mem h.1,rfl⟩)
scoped instance dReq : DecidablePred (requested x.s sub) :=
  fun _ => by unfold requested; infer_instance

def choices := Endpos.subsets (squares.filter fun t => decide (choice x.s k t))

theorem choices_eq : x.choices k=alternatives x.s k := by
  unfold choices alternatives
  congr 2; funext u; congr 1

def endChecks : Bool :=
  decide (x.s.losses < 9 ∧ x.s.losses + capD x.s.caps + x.s.d - x.s.w ≤ 9 ∧
    (∀ t ∈ squares, askOfficer x.s t → Endpoint.Screen x.s.occ k t) ∧
    (∀ t ∈ squares, ∀ z ∈ kinds, askPromo x.s t z → MayIgnore x.s.occ k t z) ∧
    (∀ t ∈ squares, threats x.s (mustBlock x.s k) t → pot x.s k t) ∧
    capD (mustBlock x.s k) + x.s.d + max 0 (x.s.losses-x.s.w) ≤ 9 ∧
    capD (mustBlock x.s k) + x.s.d + taxD (mustBlock x.s k) ≤ 9)

def endpos : List (List Sq) :=
  if x.endChecks k then
    (x.choices k).filter fun ss => decide
      (∀ t ∈ squares, threats x.s (block x.s ss) t → pot x.s k t)
  else []

theorem end_mem (h : EndposCall x.s k sub) : sub ∈ x.endpos k := by
  have ok : x.endChecks k=true := by
    simp only [endChecks,decide_eq_true_eq,capD_eq,taxD_eq]
    rw [Subsingleton.elim x.caps x.s.capsDec,Subsingleton.elim (dMust x k) (Cpp.dMust x.s k)]
    exact ⟨h.lost,h.bound,fun t _ => h.officers.1 t,fun t _ z _ => h.officers.2 t z,
      fun t _ => h.attack t,h.time,h.mid⟩
  rw [endpos,if_pos ok,List.mem_filter,choices_eq,decide_eq_true_eq]
  exact ⟨h.pick,fun t _ => h.danger t⟩

#print axioms end_mem
end Chess.Generator.Scan.Run
