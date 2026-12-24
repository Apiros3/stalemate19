import Stalemate.Search.Memo.MemoLabels
namespace Chess.Cpp.MemoDFS
open Ledger Groups Kind

variable {tg : Targets} {r : Config} {p : Pos} {l a : Labels}
    {k : Kind} {m : Move} {pending : Option Bool} {w d ex sp : Nat} {due slack : Int}

private theorem fromWhite (ok : allowed p k m=true) (side : p.turn=white) :
    p.board m.src=some (white,k) := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [←side]; exact ok.1.1.1.1.2

theorem Linked.guards (sync : Linked tg p.board l a) (ok : allowed p k m=true) :
    sourceOK tg p l pending ex k m = sourceOK tg p a pending ex k m ∧
    stepOK tg p l pending ex sp k m = stepOK tg p a pending ex sp k m ∧
    consumes tg p l k m = consumes tg p a k m := by
  cases side : p.turn
  · rcases enemy_only ok with h|⟨z,h⟩
    · simp [sourceOK,stepOK,consumes,side,h]
    · rw [side] at h
      simp [sourceOK,stepOK,consumes,side,h,(sync _ _ h).1]
  · simp [sourceOK,stepOK,consumes,side,(sync _ _ (fromWhite ok side)).1]

theorem Linked.change (sync : Linked r.tg p.board l a) (ok : allowed p k m=true)
    (rule : stepOK r.tg p l pending ex sp k m=true) :
    Cpp.change r (nodeWith p l w d pending due slack) k m =
    Cpp.change r (nodeWith p a w d pending due slack) k m := by
  cases side : p.turn
  · rcases enemy_only ok with h|⟨z,h⟩
    · simp [Cpp.change,nodeWith,pay,side,h]
    · rw [side] at h
      have miss : r.tg (l (victim p k m)).origin=none := by
        simpa [stepOK,side,h] using rule
      simp [Cpp.change,nodeWith,pay,side,h,(sync _ _ h).2 miss]
  · simp [Cpp.change,nodeWith,discarded,keep,side,(sync _ _ (fromWhite ok side)).1]

theorem Linked.admissible (sync : Linked r.tg p.board l a) (t : Tests) (m : Move) :
    Cpp.admissible r (nodeWith p l w d pending due slack) ex sp t m =
    Cpp.admissible r (nodeWith p a w d pending due slack) ex sp t m := by
  let k := asKind p m.src
  by_cases ok : allowed p k m=true
  · obtain ⟨src,step,_⟩ := sync.guards (pending:=pending) (ex:=ex) (sp:=sp) ok
    by_cases rule : stepOK r.tg p l pending ex sp k m=true
    · have eq := sync.change (w:=w) (d:=d) (due:=due) (slack:=slack) ok rule
      simp only [Cpp.admissible,nodeWith] at eq ⊢
      unfold k at *
      rw [src,step,eq]
    · simp [Cpp.admissible,nodeWith,k] at src step rule ⊢
      simp [←step,rule]
  · simp [Cpp.admissible,nodeWith,k] at ok ⊢
    simp [ok]

theorem Linked.children (sync : Linked r.tg p.board l a) (t : Tests) :
    Cpp.children r (nodeWith p l w d pending due slack) ex sp t =
    Cpp.children r (nodeWith p a w d pending due slack) ex sp t := by
  have adm := funext (sync.admissible (w:=w) (d:=d) (pending:=pending)
    (due:=due) (slack:=slack) (ex:=ex) (sp:=sp) t)
  unfold Cpp.children
  rw [adm]

inductive Equivalent (r : Config) : Node → Node → Prop where
  | intro {p : Pos} {l a : Labels} {w d : Nat} {pending : Option Bool} {due slack : Int}
      (sync : Linked r.tg p.board l a) :
      Equivalent r (nodeWith p l w d pending due slack) (nodeWith p a w d pending due slack)

variable {n u : Node} {t : Tests}

theorem Equivalent.child (eq : Equivalent r n u)
    (mem : m ∈ children r n ex sp t) :
    Equivalent r (Cpp.child r n m) (Cpp.child r u m) := by
  cases eq with
  | @intro p l a w d pending due slack sync =>
    have ok := child_allowed mem
    have adm : admissible r (nodeWith p l w d pending due slack) ex sp t m=true := by
      simp only [children,List.mem_append,List.mem_filter] at mem
      rcases mem with h|h <;> exact h.1.2
    have rule : stepOK r.tg p l pending ex sp (asKind p m.src) m=true := by
      simp only [admissible,Bool.and_eq_true] at adm
      exact adm.1.1.2
    change allowed p (asKind p m.src) m=true at ok
    have bill := (sync.guards (pending:=pending) (ex:=ex) (sp:=sp) ok).2.2
    have ch := sync.change (w:=w) (d:=d) (due:=due) (slack:=slack) ok rule
    simp only [Cpp.child,advance,nodeWith] at ch ⊢
    rw [bill,ch]
    exact .intro (sync.after ok)

theorem Equivalent.answer (eq : Equivalent r n u) (fuel : Nat) :
    (solve r fuel n).found=(solve r fuel u).found := by
  induction fuel generalizing n u with
  | zero =>
    cases eq with
    | intro sync =>
      rw [solve.eq_1,solve.eq_1,sync.inspect]
  | succ d ih =>
    have i : inspect r n=inspect r u := by cases eq with | intro sync => exact sync.inspect
    cases view : inspect r n with
    | reject | success => rw [solve.eq_1,solve.eq_1,←i,view]
    | branch ex sp t =>
      have same : children r n ex sp t=children r u ex sp t := by
        cases eq with | intro sync => exact sync.children t
      apply Bool.eq_iff_iff.mpr
      rw [branch_found view,branch_found (i.symm.trans view),←same]
      constructor <;> rintro ⟨m,mem,h⟩ <;> refine ⟨m,mem,?_⟩
      · rwa [←ih (eq.child mem)]
      · rwa [ih (eq.child mem)]

#print axioms Equivalent.answer
end Chess.Cpp.MemoDFS
