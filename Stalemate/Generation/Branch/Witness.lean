import Stalemate.Generation.Branch.Projection
namespace Chess.Branch.Control
open Ledger Kind

/-- Total functions to evaluate concrete records. Their outputs are used
    only with a separate proof that the complete move list is legal. -/
def mover (p : Pos) (m : Move) : Kind := ((p.board m.src).getD (true,king)).2

def finish : Pos → List Move → Pos
 | p, [] => p
 | p, m::ms => finish (after p (mover p m) m) ms

def labels (roof : Nat) : Pos → Labels → List Move → Labels
 | _, l, [] => l
 | p, l, m::ms => labels roof (after p (mover p m) m)
     (record roof p l (mover p m) m) ms

theorem replay {p q : Pos} {ms : List Move} (ok : play p ms = some q)
    (l : Labels) (roof : Nat) :
    q=finish p ms ∧ Trace roof p l ms q (labels roof p l ms) := by
  induction ms generalizing p l with
  | nil => simp only [play,Option.some.injEq] at ok; subst q; exact ⟨rfl,.nil⟩
  | cons m ms ih =>
    cases e : move? p m with
    | none => simp [play,e] at ok
    | some r =>
      simp only [play,e,Option.bind_some] at ok
      obtain ⟨k,legal,rfl⟩ := step_iff.mp e
      have h := legal
      simp only [allowed,Bool.and_eq_true] at h
      have kind : mover p m=k := by simp [mover,of_decide_eq_true h.1.1.1.1.2]
      obtain ⟨a,b⟩ := ih ok (record roof p l k m)
      rw [finish,labels,kind]
      exact ⟨a,.cons legal b⟩

def sample := loyd.map mirrorMove
def board := finish darkStart sample
def logAt (roof : Nat) := labels roof darkStart birth sample

def results (roof : Nat) : List Int :=
  [Mode.labor,.losses,.arrivals,.combined].map fun m => mass roof m board.board (logAt roof)
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem run : play darkStart sample = some board ∧ board.turn=white ∧ stale board=true := by
  have ok := loyd_is_stalemate
  cases game : play start loyd with
  | none => simp [endsStale,game] at ok
  | some q =>
    have s : stale q=true := by simpa [endsStale,game] using ok
    have bounds : ∀ c, start.royal c ∈ squares := by intro c; cases c <;> decide
    have mv := mirror_play game bounds
    rw [mirror_start] at mv
    have e : mirror q=board := (replay mv birth 5).1
    have mate := mirror_stale (royal_bounds_play game bounds) s
    rw [e] at mate mv
    exact ⟨mv,by decide +kernel,mate⟩

theorem numbers : results 5 = [8,-10,3,1] ∧ results 3 = [8,-10,1,-1] ∧
    total (priceAt board) = 4 := by decide +kernel
#print axioms numbers

theorem net_number : total (Defence.retained board (logAt 5)) = 0 := by decide +kernel

theorem label_agreement {l r : Labels} (p : Pos) (ms : List Move) (eq : Agreement l r) :
    Agreement (labels 5 p l ms) (labels 3 p r ms) := by
  induction ms generalizing p l r with
  | nil => exact eq
  | cons m ms ih =>
    rw [labels,labels]
    exact ih _ (eq.record p _ m _ _)

theorem valid (roof : Nat) : Valid roof board.board (logAt roof) :=
  (history (replay run.1 birth roof).2 (initial_valid roof) run.2.1).1

theorem high : Bounds 5 board.board (logAt 5) 8 9 := by
  have nums := numbers.1
  simp only [results,List.map_cons,List.map_nil,List.cons.injEq] at nums
  refine ⟨valid 5,?_⟩
  intro mode
  cases mode <;> simp only [nums.1,nums.2.1,nums.2.2.1,nums.2.2.2.1] <;> decide +kernel

theorem lowBounds : Bounds 3 board.board (logAt 3) 8 9 := by
  have nums := numbers.2.1
  simp only [results,List.map_cons,List.map_nil,List.cons.injEq] at nums
  refine ⟨valid 3,?_⟩
  intro mode
  cases mode <;> simp only [nums.1,nums.2.1,nums.2.2.1,nums.2.2.2.1] <;> decide +kernel

/-- The real endpoint after 19 plies also passes the short search with
    the smaller budgets of 17 and 18 plies. No shorter game is claimed. -/
theorem false_positive {W : Nat} (enough : 8 ≤ W) :
    ∃ cs, EndpointCase W 9 board (logAt 5) cs := by
  have h := Endpoint.terminal (Or.inr rfl) run.1 run.2.1 run.2.2
  have tr : Trace 5 darkStart birth sample board (logAt 5) := (replay run.1 birth 5).2
  obtain ⟨cs,sh,long,rd⟩ := tr.from_start_detours (Or.inr rfl)
  have same : Agreement (logAt 5) (logAt 3) :=
    label_agreement darkStart sample (fun _ => ⟨rfl,rfl⟩)
  have net : total (priceAt board) + total (Defence.retained board (logAt 5)) ≤ (9:Int) :=
    by rw [numbers.2.2,net_number]; decide
  have cert := from_totals h (widen high enough (Nat.le_refl 9))
    (widen lowBounds enough (Nat.le_refl 9)) same sh long rd net
  exact ⟨cs,assemble cert (by rw [numbers.2.2]; decide)⟩

theorem both_nonempty : Survivor 8 9 ∧ Survivor 9 9 :=
  ⟨⟨board,logAt 5,false_positive (by decide)⟩,⟨board,logAt 5,false_positive (by decide)⟩⟩

#check false_positive
#print axioms both_nonempty
end Chess.Branch.Control
