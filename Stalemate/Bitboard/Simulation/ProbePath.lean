import Stalemate.Bitboard.Simulation.ProbeDebit
import Stalemate.Bitboard.Geometry.GeoRule
namespace BitSearch.Correct.Physical
open Chess Chess.Cpp Chess.Cpp.MemoDFS Chess.Ledger BitSearch.Fast
set_option maxHeartbeats 1300000
set_option maxRecDepth 30000
variable {r : Chess.Cpp.Config} {x y : Frame} {n : Node} {v : Victim} {ex sp : Nat}
  {k : Kind} {cfg : Config} {t : Chess.Move} {m : BitSearch.Move} {tests : Chess.Groups.Tests}

/-- Histories ensure that assumptions about component masks never need to
hold on invented boards satisfying only a subset of the representation. -/
inductive History (cfg : Config) (r : Chess.Cpp.Config) : Frame → Node → Prop
  | start (c : Side) (w a : Nat) (hw : w≤9) (ha : a≤9) :
    History cfg r (initial cfg c w a) (Chess.Cpp.root r c w a 0)
  | push {x y n ex sp tests m t} (pre : History cfg r x n)
    (path : Chess.Cpp.inspect r n = .branch ex sp tests)
    (member : t∈Chess.Cpp.children r n ex sp tests)
    (issue : Issued cfg.g x.b x.c m)
    (played : attempt ⟨cfg,false,0⟩ x ex sp m = some y)
    (id : Matched n m (asKind n.p t.src) t) :
    History cfg r y (child r n t)

def StateRel (cfg : Config) (r : Chess.Cpp.Config) (x : Frame) (n : Node) :=
  History cfg r x n ∧ Rel r x n

/-- A step of the ordered move list in each implementation. -/
def Corresponds (cfg : Config) (x : Frame) (n : Node) (ex sp : Nat)
    (y : Frame) (t : Chess.Move) : Prop :=
  ∃ m, Issued cfg.g x.b x.c m ∧ attempt ⟨cfg,false,0⟩ x ex sp m = some y ∧
    Matched n m (asKind n.p t.src) t

def Changes (cfg : Config) (r : Chess.Cpp.Config) : Prop :=
  ∀ x y n v ex sp tests m t,
    History cfg r x n → Aligned r x n v →
    Chess.Cpp.inspect r n = .branch ex sp tests → t∈Chess.Cpp.children r n ex sp tests →
    allowed n.p (asKind n.p t.src) t=true →
    Issued cfg.g x.b x.c m → Site.Safe x.b m x.c →
    attempt ⟨cfg,false,0⟩ x ex sp m = some y →
    Matched n m (asKind n.p t.src) t →
    y.b=x.b.make m (consumes r.tg n.p n.l (asKind n.p t.src) t) ∧ y.c=1-x.c ∧
    y.w=(child r n t).w ∧ y.a=(child r n t).a ∧ y.pending=(child r n t).pending.isSome ∧
    y.dom=(child r n t).doomed ∧ y.slack=(child r n t).slack

def Round (cfg : Config) (r : Chess.Cpp.Config) : Prop :=
  ∀ x n v, History cfg r x n → Aligned r x n v →
    0 ≤ n.slack → dNeed r n ≤ n.w → 0 ≤ n.doomed →
    ∀ a : BitSearch.Acc, a.status=0 →
    let opt := Run.mk cfg false 0
    match Chess.Cpp.inspect r n with
    | .reject => gate opt x a = Gate.stop (bump a)
    | .success => gate opt x a = Gate.stop {bump a with status:=1}
    | .branch e s p => ∃ src dst, gate opt x a = Gate.branch e s src dst (bump a) ∧
      Paired (Corresponds cfg x n e s) (Correct.children opt x e s src dst)
        (Chess.Cpp.children r n e s p)

theorem liveTime (br : Chess.Cpp.inspect r n = .branch ex sp tests) : timeLeft n=true := by
  unfold Chess.Cpp.inspect at br
  split at br <;> try contradiction
  dsimp only at br
  split at br <;> try contradiction
  split at br <;> try contradiction
  split at br <;> try contradiction
  split at br <;> first | assumption | contradiction

theorem transfer_pairs {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h : Paired R xs ys) (step : ∀ x y, y∈ys → R x y → S x y) : Paired S xs ys := by
  induction h with
  | nil => exact .nil
  | cons first _ ih =>
    exact .cons (step _ _ (by simp) first)
      (ih (fun x y mem => step x y (List.mem_cons_of_mem _ mem)))

end BitSearch.Correct.Physical
